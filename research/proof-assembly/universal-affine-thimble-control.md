# Universal affine thimble control: original-X localization attack

Base: `7d8ded91f2da2b2e9182e36a5c8f919b2eb4075a`.
Target unchanged: `GSTHodgeProofSpine.GSTHypothesis` for the canonical
family. This work attacks arbitrary X, not a new special family.
It combines the owner's November 13 primitive thimble carry with
actual relative monodromy, exact finite-field control, and a
localization criterion for an arbitrary singular hyperplane.

## 1. Genuine relative extension on arbitrary X

Let X be smooth connected projective of even complex dimension
n=2p≥4, with a sufficiently high very ample L. Put B=|L|,
U the smooth-section locus, and D=D_s for a base point s∈U.
All homology and cohomology below initially have rational coefficients.
Define

    P=H_n(X)/im(H_n(D)→H_n(X)),
    V=ker(H_(n−1)(D)→H_(n−1)(X)),
    E=H_n(X,D).

The homology sequence gives 0→P→E→V→0. The middle pairing on
H_(n−1)(D) is alternating and restricts nondegenerately to V:
under duality the complementary inherited subspace i^*H^(n−1)(X)
has the nondegenerate pairing ∫_X L α β by hard Lefschetz.
The dual P* identifies with the primitive middle cohomology of
X: weak/hard Lefschetz give ker i^*=ker(L cup −) in degree n.
In particular each prescribed primitive rational Hodge α is a
nonzero functional on P (unless already zero). No new source
cycle has been put into P or E.

The pairs (X,D_s) form a topological local system over U, and
relative monodromy acts trivially on P. Choose one rational linear
splitting E=P⊕V. A node thimble t_i∈E has boundary v_i∈V; write
it as (a_i,v_i). In particular a_i∈P, not a synthetic wave charge.
For an ordinary nodal meridian g_i with v_i≠0, relative
Picard–Lefschetz in this splitting is

    g_i(x,w)=(x+ε_i <w,v_i>a_i, w+ε_i <w,v_i>v_i),  ε_i=±1.

One way to check the relative formula: monodromy can be supported
in a Milnor ball after transporting along the chosen vanishing path.
Its chain variation is a multiple of the local rank-one relative
thimble. Its boundary is the ordinary Picard–Lefschetz variation,
which determines the multiple since v_i≠0. Signs are immaterial
below because both inverse and all integer powers are allowed.
This is an actual pair monodromy, not a proposed Chow action.

## 2. Compact thimbles span the entire relative extension

This strengthens the earlier affine thimble relation by placing
all primitive directions in one genuine compact-pair extension.
Take a generic Lefschetz pencil in B, with smooth base locus
Z=D∩D' of codimension two. Let π:X'→X be its blowup, f:X'→P¹
the resulting pencil, and identify its smooth fiber with D
(blowing up a Cartier divisor in D is the identity). Its exceptional
divisor is Z×P¹ because N_(Z/X)=L|Z⊕L|Z.

First H_n(X',D)→H_n(X,D) is surjective. Indeed π_* on absolute
H_n is surjective by the degree-one push–pull. The two boundary
kernels in H_(n−1)(D) are equal. To see this, use the degree
n−1 blowup cohomology formula for X': the exceptional term is
j_*q^*H^(n−3)(Z). Restricting it to D gives the push from Z to D
of a class inherited from X, since H^(n−3)(X)→H^(n−3)(Z)
is an isomorphism by weak Lefschetz. Its restriction is thus
L|D times the inherited class. Therefore the image of
H^(n−1)(X') on D equals the image from X; dualizing yields
identical homology kernels. Now chase the two pair sequences:
lift the prescribed boundary first, then lift the remaining
absolute H_n(X) class. This proves the surjectivity assertion.

Choose a closed disk Δ in the pencil base containing all critical
values, with D over a point on its boundary. The Lefschetz handle
decomposition over Δ says that H_n(f^−1(Δ),D) is spanned by the
actual vanishing thimbles, one for each node. For the complementary
disk the fibration is smooth and topologically trivial; excision
and the relative product formula identify

    H_n(X', f^−1(Δ)) ≅ H_(n−2)(D).

The map H_(n−2)(Z)→H_(n−2)(D) is surjective by the dual of weak
Lefschetz in degree n−2 for the smooth ample divisor Z in D.
Consequently the exceptional product cycles b×[P¹] with
b∈H_(n−2)(Z) map onto the displayed relative group. This follows
also by restricting the product to the complementary disk, where
its relative root is the fiber class b. All these product cycles
have zero pushforward in H_n(X), by naturality of the homology
cross product for π|_(Z×P¹)=projection to Z followed by inclusion.

For any class in H_n(X',D), subtract such an exceptional product
cycle with the same image in H_n(X', f^−1(Δ)). The triple exact
sequence lifts the difference from H_n(f^−1(Δ),D). Apply π_*:
the exceptional product vanishes and each thimble maps to the
usual genuine thimble in (X,D). Together with surjectivity this
proves

    span_Q{t_i : pencil nodes}=E.

In particular the v_i span V. No Hodge hypothesis was used in
this global topological theorem. Sufficiently high L gives V≠0:
Gauss–Bonnet on D_m∈|mH| yields χ(D_m)=−m^n∫_X H^n+O(m^(n−1)),
and all Betti numbers except b_(n−1) are fixed by weak Lefschetz
and duality. Thus dim V grows with m.

## 3. Connected nodal direction graph on the full linear system

For high m, the one-node incidence over X is irreducible: the
condition that the section and its first jet vanish at x is a
surjective linear condition on its global sections. Its generic
member is an ordinary node with no other singular points, by
second-jet generation and independent first jets at distinct
points. Its projective image is the irreducible discriminant
hypersurface. The smooth ordinary-node stratum is dense and
connected. The meridians around that stratum are conjugate
(up to coherent orientation and transport), and normally
generate π_1(U): a disk contracting any loop in projective B
can be put in general position to meet the discriminant only
transversely at these smooth points. Thus the monodromy group
is generated by all these conjugated nodal meridians.

In particular the node v_i directions form one orbit of lines,
and none is zero because they span nonzero V. The monodromy
representation on V is irreducible: if W⊂V is invariant and
nonzero, nondegeneracy and the spanning v_i supply w∈W and
v_i with <w,v_i>≠0; subtracting a transvection from the identity
then gives v_i∈W. Its entire orbit spans V, hence W=V.

The graph on the nodal directions, joining two directions if
their intersection is nonzero, is connected. Otherwise spans
of distinct components are orthogonal, and each is preserved
by all transvections, contradicting irreducibility. Choose a
finite set of actual thimbles containing a spanning pencil
packet and enough additional transported nodal thimbles to make
the boundary graph connected. This finite set exists by taking
finitely many finite graph paths between the pencil directions.
Call it S. Its relative thimbles span E, its boundary directions
span V, and their nonzero intersection graph is connected.

## 4. Universal finite-field transvection control (proved)

Choose compatible lattices in P,E,V and a rational splitting.
For instance start with the free lattices from integral homology,
saturate P in E, and choose rational bases; if necessary invert
one finite integer D to make the intersection pairing,
coordinates, and chosen finite monodromy matrices integral over
Z[1/D]. By enlarging D exclude the determinants of chosen spanning
minors in E and V, the nonzero entries along a spanning tree in
the boundary graph, and the determinant of the alternating
form on V. Thus for every odd prime q not dividing D, the entire
chosen finite packet retains its spans, nondegenerate form and
connected graph after reduction to F_q. We prove the exact
group statement for every such q, with no growth/rank cutoff.

### Linear lemma

Let k=F_q, q odd prime. Let a set of nonzero vectors span a
nondegenerate symplectic space V_k and have connected
nonorthogonality graph. The group generated by their symplectic
transvections is Sp(V_k).

Proof. Since k is the prime field, integer powers of a
transvection supply every parameter in k. Let Dirs be the
set of directions whose transvections with every parameter
belong to the group. Dirs is stable under scalar multiplication
and under conjugation by the group. In particular if u,v are
in Dirs with <u,v>≠0, then u+c v is in Dirs for all c for
which it is nonzero. Two nonorthogonal directions therefore
supply all directions of their two-dimensional symplectic
span W.

Inductively suppose all nonzero directions of a nondegenerate
W are available. Their transvections generate Sp(W), acting
trivially on W^⊥ (the ordinary elementary transvection proof
of symplectic Gaussian elimination is given below). If W≠V,
connectedness and spanning provide a generator w=x+u with
0≠x∈W, 0≠u∈W^⊥. Its Sp(W) conjugates give u+x' for every
nonzero x'∈W. By spanning find another generator v=y+z with
<z,u>≠0, y∈W,z∈W^⊥.

If y≠0, its conjugates give z+y' for all nonzero y'∈W.
Fix x'≠0. For any t≠0 the vectors u+x' and t z−x'
are both available and nonorthogonal, so u+t z is available.
The choices t=1 and t=−1 give nonorthogonal vectors because
2≠0. Combining them supplies the pure directions u and z.
If y=0 we already have z; combine u+x' with z to get
u+z+x'. Combine this with u−x' to get 2u+z, then combine
with z to get u. Again each operation uses nonzero pairing.
Thus the nondegenerate span Z=span(u,z) has all its directions,
and the group contains Sp(W)×Sp(Z). This acts transitively
on pairs of nonzero vectors in W and Z, so conjugating the
available u+x' supplies all mixed directions. All nonzero
vectors of W⊕Z now belong to Dirs. Increase the dimension by
two until it is all V. This proves the lemma.

For clarity, the elementary transvection assertion used in
this induction does not require a classification of finite
groups. Transvections of all directions act transitively on
nonzero vectors: if <a,b>≠0, a transvection in direction b−a
sends a to b; otherwise use an intermediate c nonorthogonal
to both (exists over an odd field). To send an arbitrary
symplectic basis to a fixed one, first align the first vector
e. The stabilizer of e contains transvections in e^⊥.
For vectors f,f' with <e,f>=<e,f'>=1, their difference lies
in e^⊥. If <f,f'>≠0, one such transvection aligns f and f'.
Otherwise use f''=f+t e with t≠0 chosen so <f'',f'>≠0;
since <e,f'>=1 this holds for any t≠0 when the original pairing
is zero. Each aligning direction stays in e^⊥. After e,f
are aligned, work recursively in their symplectic orthogonal
complement. This proves generation of every symplectic matrix.

### Affine extension theorem, simultaneously for all primitive directions

Over k write E_k=P_k⊕V_k. Let G be the actual reduction of the
group generated by S; it is a subgroup of
Hom(V_k,P_k)⋊Sp(V_k), with block action fixing the P coordinate
pointwise. Its projection is full Sp by the lemma. The kernel
K is an additive subgroup of Hom(V_k,P_k), hence a k-linear
subspace because k is prime. It is invariant under right
composition by Sp(V_k), by conjugation using any lift.
The k-linear algebra spanned by Sp(V_k) is End(V_k): subtract
Id from the transvections to obtain rank-one maps N_v with
N_v(w)=<w,v>v. Products N_v N_u give the arbitrary rank-one
maps v<w,u> whenever <u,v>≠0; for <u,v>=0 split u into two
vectors pairing nontrivially with v. These rank-one maps span
End(V_k). Thus K is invariant under right composition by
EVERY endomorphism. Put P'=sum_(A∈K) im A⊂P_k. Composing by
rank-one maps isolates each value A(w) times any linear
functional V_k→k, giving K=Hom(V_k,P').

If P' is proper, choose nonzero λ:P_k→k annihilating P'.
Push out E_k along λ to k⊕V_k. The image G_λ still projects
onto Sp(V_k), but its projection has trivial kernel: any
translation projecting to identity came from K and λ kills it.
Consequently its unique lift of the central element −Id is
central. On the affine torsor

    A_λ={u∈(k⊕V_k)* : u(1,0)=1}

that lift acts by an affine map with linear part −Id. It has
one unique fixed point (2 is invertible). Since it is central,
that point is fixed by all G_λ. Invariance under the i-th
relative transvection gives u(λ(a_i),v_i)=0 for every i (the
functional <−,v_i> is nonzero). But the images of the t_i
span the pushout k⊕V_k. This forces u=0, contradicting
u(1,0)=1. Therefore P'=P_k, and the whole translation kernel
occurs in G. We have proved

    G = Hom(V_k,P_k) ⋊ Sp(V_k)

for all sufficiently large odd primes, for a finite packet of
ACTUAL relative monodromies of the original arbitrary X. This
is stronger than nonzero determinant on one model: every
linear monodromy and every pure translation is a finite word
modulo q, simultaneously in all primitive directions. The
words can depend on q and need not be pure translations over Q.
This is a universal topology/monodromy theorem, not yet a
realized native Chow correspondence theorem.

## 5. Global rational affine closure and the exact nontriviality

Over Q the same spanning thimble argument shows directly that
no nonzero λ∈P* admits a global invariant relative lift in E*.
Indeed an invariant lift annihilates all t_i and cannot extend
λ. The connected Zariski closure of the linear group is Sp(V):
integer transvection powers supply their algebraic one-parameter
subgroups. The direction proof of §4 works over an algebraically
closed field of characteristic zero once all such parameters
are available. The translation kernel of the full Zariski
closure is a vector subspace, invariant under Sp(V), hence of
the form Hom(V,P') by the same rank-one argument. If P' were
proper, push out by a nonzero functional over the algebraic
closure annihilating P'. The center −Id again gives an invariant
affine lift, impossible by spanning. Therefore the Zariski
closure equals Hom(V,P)⋊Sp(V). This algebraic closure conclusion
does not say the discrete rational subgroup contains exact
pure translations. A Zariski-dense subgroup can have a smaller
intersection with a closed subvariety than its closure does.

## 6. Local source extraction for ANY singular hyperplane

This is the source step, now stated without requiring nodes or
normal-crossing singularities in the special hyperplane. For
s0∈B let D0 be the singular divisor at s0 and choose a small
analytic neighborhood N of s0. The relative local system on
U∩N has its affine torsor A_α of lifts of the fixed original
primitive α by E*→P*. If the image of its local monodromy
has NO common fixed point, then

    i_0^* α ≠ 0 in H^n(D0,Q).

Proof by contrapositive. If the restriction vanishes, choose a
small neighborhood W of D0 in the compact X that deformation
retracts to D0 (triangulate the complex algebraic pair and use
a regular neighborhood). Then α|W=0. Shrink N so that every
D_s for s∈N lies inside W, possible by compactness of X and
closedness of the universal incidence. The pair sequence gives
a lift of α in H^n(X,W,Q). Its restrictions to H^n(X,D_s,Q)
form an invariant local relative class: these come from one
fixed pair through the continuous family of pair inclusions.
Equivalently the whole local family of pairs maps to (X,W).
Hence its dual functional on relative homology gives a common
fixed point of the affine local monodromy, contradiction.
The same implication holds over F_q with the appropriate
integral mod-q relative class and restriction, without requiring
Hodge theory in characteristic q. We use only complex
degenerations, not a reduction of the variety to characteristic q.

When D0 has simultaneous ordinary nodes, the converse is also
explicit. In a transverse smoothing the trace of the nearby
fiber to D0 is homotopy equivalent to D0 by the Milnor collapse.
Its relative homology over the smooth fiber consists of the
local thimbles t_1,...,t_s. The pair sequence identifies their
boundary relations with images of absolute classes of the
trace, and hence of D0 in X. Since α kills the smooth fiber,
its restriction to D0 is nonzero exactly when some relation
Σ c_i v_i=0 satisfies Σ c_i α(a_i)≠0. This is the owner's
simultaneous-node quotient law, now connected to the compact
relative extension. For independent nonzero v_i every such
local affine system has a fixed point, regardless of the
large global monodromy. If a vanishing cycle is zero, use the
relation criterion directly rather than the transvection
fixed-point test (that monodromy can be trivial).

For rational Hodge α, nonzero i_0^*α is precisely the input of
`singular-hyperplane-universal-source.md`: pull to a smooth
resolution of a detecting divisor, pair with the complementary
lower-codimension Hodge class, and push its actual cycle to X.
For nodal normal divisors in dimension n=2p, that extraction
uses codimension p−1. The same extraction applies to other
proper divisors after taking resolutions of individual components
and using top-weight purity. Careful: a middle-degree detection
theorem alone does NOT justify the arbitrary-codimension induction.
For p<n/2, carrying to X×P^(n−2p) increases the middle codimension,
so subsequent lower-codimension extraction can be circular. The
existing arbitrary-dimension cut criterion uses h^(n−2p)γ on X
itself, and its genuine detector is additionally required unless
one proves the carried middle sources independently of that
induction. Once actual sources for all weights are obtained,
the original strict word compiler and landing apply unchanged.

## 7. Reduce genuine local detection to finite-field tests at fixed degree

Fix X and one degree m, and consider the entire proper universal
hyperplane incidence over |mH|, allowing singular and nonreduced
fibers (Betti cohomology ignores nilpotents). There is a finite
stratification of the projective parameter by connected strata
on which its integral cohomology local systems and the restriction
maps from the constant H^n(X,Z) are locally constant. This follows
from proper topological constructibility/stratified triviality
of a complex algebraic family. In particular the kernels of
these restriction maps are constant along each stratum, since
the source is constant. Choose one representative of each stratum.
There are only finitely many different rational restriction kernels
at this FIXED degree, even though the system contains infinitely
many divisors.

For an integral lift α_Z of a fixed rational α after clearing
denominators, consider its restriction to all these representatives.
If every rational restriction vanishes, all its integral images
are torsion. There are only finitely many representative cohomology
groups, so the orders of their torsion subgroups have a finite
common multiple. Away from primes dividing that integer, every
such torsion image has zero reduction in mod-q cohomology.
Conversely if one rational restriction is nonzero, its free
integral coordinates are not all zero, and its mod-q restriction
is nonzero for all but finitely many primes. Hence the following
are equivalent at ONE FIXED DEGREE:

    ∃ D0 with i_0^*α ≠ 0 over Q;
    for arbitrarily large primes q, ∃ D_q with i_q^*α_Z ≠ 0 over F_q;
    for all sufficiently large primes q, ∃ D_q with i_q^*α_Z ≠ 0 over F_q.

The D_q need not be the same divisor. No unbounded-degree limit
or bounded-denominator Chow existence assumption is used.
The same argument with a matrix on a fixed finite rational
primitive Hodge basis gives a simultaneous rank criterion:
stack the finitely many restriction maps and exclude the finitely
many primes of torsion and nonzero maximal minors. The rational
rank and mod-q rank then agree. In particular it suffices to prove
full rank of the local detection maps at arbitrarily large primes.
The finite set of bad primes may depend on X, m, and the lattice,
not on the chosen fiber. No claim that it is explicitly small.

Combined with §6, this is a new modular source construction
criterion: for every nonzero primitive rational Hodge α, find a
fixed sufficiently high degree m and arbitrarily large primes q
for which a genuine singular member of |mH| has local affine
monodromy with no fixed point modulo q. This would produce a
rational detecting divisor and, by the already proved extraction
under the lower-codimension Hodge input, an actual primitive
algebraic source in the middle case. The global finite-field
theorem of §4 provides every desired affine translation at each
such q; the unproved step is locating them in a LOCAL subgroup
at a divisor, or obtaining local fixed-point failure by another
Hodge-sensitive condition. One cannot discard the fixed-degree
requirement when passing from finite coefficients to Q.

## 8. Adversarial localization tests (not merely unsuccessful search)

### A. Full affine control is insufficient without Hodge type

Take a smooth projective even-dimensional X with H^(n,0)(X)≠0,
for example a product of n elliptic curves. Any class in H^(n,0)
is middle-primitive. Its restriction to EVERY projective divisor
D0 (including singular and reducible ones) is zero. Indeed a
resolution of each irreducible component has dimension n−1,
so the pullback of a holomorphic n-form vanishes. For a proper
singular divisor the top-weight piece Gr^W_n H^n(D0,Q) injects
into the direct sum of the H^n of the smooth component
resolutions (use a proper smooth hyperresolution). Since the
image of H^n(X,Q) is pure of weight n by strictness, zero on
those resolutions implies zero on D0 itself. This reasoning
applies to the complexification and Hodge decomposition.

The intersection of the rational primitive kernels of all these
restrictions, over all positive degrees, is a rational Hodge
subspace of the primitive space. In finite dimension any such
intersection is already some finite intersection. Its
complexification contains the nonzero H^(n,0). It therefore
has a nonzero RATIONAL primitive member α (not necessarily of
type (p,p)). The global thimble and finite-field translation
theorems apply to this α at every sufficiently high degree.
But all genuine local restrictions vanish rationally, so all
local affine monodromies admit a fixed point by §6, and at any
fixed degree all reductions of its integral restriction vanish
for sufficiently large primes by §7. Thus even full global
modular affine control, for every large prime and every high
degree, does NOT force a local detector. This is a counterexample
to a tempting purely monodromy-topological localization law,
not a counterexample to universal GST. A successful proof must
use the rational Hodge condition on α in this implication.

### B. More independent node conditions cannot force a relation by count

For m→∞, Riemann–Roch/Serre vanishing give

    dim |mH| = m^n deg_H(X)/n! + O(m^(n−1)),
    dim V_m = m^n deg_H(X) + O(m^(n−1))

(the second equality was computed in §2). A prescribed node
at a freely chosen point imposes n+1 jet equations before
allowing the n-dimensional point to move; on the independent
jet locus a moving node costs one parameter. Consequently the
number of independent node conditions feasible in this linear
system is asymptotically at most dim V_m/n!, and prescribing
the node positions independently costs yet another factor n+1.
A brute count of imposed independent generic nodes cannot
force more vanishing cycles than the rank of V. This does
not rule out dependence among fewer cycles on special loci.
It rules out a proposed pigeonhole proof from independent
jet interpolation alone. Such an argument needs a special
configuration with a demonstrably dependent vanishing packet
and a nonzero α-evaluation, not merely a large number of nodes.

### C. Global pure translations need not be single-fiber translations

For a local packet with all v_i nonzero, pairwise orthogonal,
and independent, every affine coefficient tuple λ(a_i) is
solved by a functional V→Q, by extending an arbitrary functional
on the span of the v_i. The same holds modulo good primes.
Consequently this local group has a fixed point even if the
GLOBAL group is as large as possible. Conjugating it by a
monodromy translation moves that fixed point and never destroys
existence of a fixed point. In particular one cannot independently
conjugate two node meridians by different global words, call
both of them local to the same divisor, and conclude their
fixed-point equations are incompatible. Simultaneous localization
of the lifted thimbles is a genuine geometric constraint.

## 9. The exact Hodge-sensitive continuation

For a rational (p,p) class α, the compact-pair cohomology
extension pushed back along Q(−p)→P* is an extension of mixed
Hodge structures as the smooth divisor varies (after twisting,
an extension of a weight-minus-one vanishing variation by Q(0)).
The corresponding normal function has the affine monodromy
just analyzed. For a general rational primitive vector this
Hodge-theoretic extension is not available. Thus admissibility
and the Hodge filtration are now the mathematical structures
that distinguish the desired targets from the explicit
non-Hodge global-to-local counterexample of §8A.

To test a possible sheaf globalization argument, let j:U→B
and write L for the vanishing local system, with its usual
intermediate extension IC_B(L)[−dim B] normalized to be L in
ordinary degree zero on U. The degree-zero cohomology sheaf
is j_*L and the truncation triangle gives the low-degree exact
sequence

    0 → H¹(B,j_*L) → IH¹(B,L)
      → H⁰(B, H¹(IC_B(L)[−dim B])) → H²(B,j_*L).

In particular local higher-cohomology data do not exhaust
an IH¹ class merely because B is simply connected: the
constructible sheaf j_*L is not constant. To obtain a proof
by this method one needs a Hodge-sensitive reason that a
primitive Tate class cannot persist in the globally obstructed,
locally split part. The full affine monodromy argument cannot
supply it by itself, as §8A demonstrates in actual geometry.
We have not asserted a new vanishing theorem for H¹(B,j_*L).

No universal primitive algebraic source is claimed at this
checkpoint. The new results are universal relative homology
spanning, exact global modular group control, and a genuinely
local modular-to-original-X geometric source criterion. The
original GST single-word target and its proved modus ponens
remain unchanged.

## 10. Noncircular universal reduction: spread middle sources back to X

The warning in §6 concerning projective carry is real, but there
is a different classical geometry which REMOVES that induction
problem. We prove it here. Unlike projective carry, it decreases
rather than increases the dimension of the middle problem, then
returns an actual source of the CORRECT codimension to X.

**Theorem (middle-to-all-codimensions source spread).** Fix p≥1.
Assume rational Hodge algebraicity in codimension p−1 on all
smooth projective varieties. Suppose every nonzero rational
primitive middle Hodge class on every smooth projective 2p-fold
has a detecting projective divisor (equivalently, has a detecting
actual codimension-p rational cycle under the lower-codimension
hypothesis). Then rational Hodge algebraicity in codimension p
holds on ALL smooth projective varieties, and the proof produces
an actual class on the original X. It is enough to have middle
source detection on very general smooth fibers of each linear
projection constructed below.

In particular the middle fixed-degree modular-localization
criterion of §7, established for every p, would suffice for the
ENTIRE universal GST target by codimension induction; no separate
below-middle monodromy construction or algebraic inverse to hard
Lefschetz is necessary. This is a proved implication, not a proof
of that modular-localization input.

**Proof, Step A: middle.** On a smooth 2p-fold, the nonprimitive
Hodge subspace h Hdg^(p−1) is algebraic by the assumed lower
codimension. For a nonzero primitive α, the detecting hyperplane
and resolved-source theorem give an actual codimension-p cycle
whose α-period is nonzero. Orthogonality of primitive and
nonprimitive parts and definiteness of the primitive Hodge
pairing give full primitive algebraic span: otherwise a nonzero
rational primitive vector in the orthogonal complement would
contradict its detector. This proves middle Hodge algebraicity,
including exact representatives, under the stated hypothesis.

**Step B: let X have dimension n>2p.** Put r=n−2p>0, choose a
very ample h, and choose r+1 sufficiently general global sections
s_0,...,s_r of its line bundle. Their common zero set S is a
smooth complete intersection of dimension n−(r+1)=2p−1. Blow it
up to get π:X'→X with exceptional divisor E, resolving the
rational linear projection to f:X'→P^r. Its class relation is

    f^*O(1) = π^*h − [E]       in H²(X').

A general fiber W_b is the smooth complete intersection of r
linear combinations of these sections in X, of dimension 2p.
Its strict transform is isomorphic to W_b because the base locus
S is a Cartier divisor in W_b. Near S, smoothness of these
intersections follows from the independent normal derivatives of
the r+1 defining sections. Away from S, general smoothness follows
from generic smoothness of f and Bertini. Work over a nonempty
connected open B0 where f is smooth and projective and the usual
complete-intersection Lefschetz comparisons hold.

For any primitive rational Hodge γ∈H^(2p)(X), i.e.
    h^(r+1) γ=0,
its restriction γ_b to each such W_b is nonzero if γ≠0 by weak
Lefschetz at middle degree. It is primitive in W_b: the Gysin
map H^(2p+2)(W_b)→H^(2p+2+2r)(X) is injective since its dual
restriction in degree 2p−2 is an isomorphism. The image of
h|W_b · γ_b under that Gysin map is h^(r+1)γ=0. Thus
h|W_b · γ_b=0. Also

    γ|S = 0,          π^*γ · [E] = 0.

The first identity follows by duality: H^(2p−2)(S) is inherited
from X by weak Lefschetz, and pairing γ|S with such a restriction
is ∫_X γ β h^(r+1)=0. For the second, restrict π^*γ to E; its
restriction is pulled back from S and hence zero. Push along the
divisor inclusion to obtain the stated vanishing. This exact
exceptional cancellation is the essential GST primitive return.

**Step C: spread actual detecting cycles, with no variational
Hodge conjecture assumption.** On every smooth fiber W_b, the
middle Hodge theorem already proved in Step A gives an actual
rational codimension-p cycle detecting γ_b. It even gives a
cycle of class γ_b itself, but only detection is needed.
The rational class γ_b is flat because γ comes from X.

Here are the details ensuring a genuinely algebraic spread.
Parametrize effective cycles of every degree by the relative
projective Chow spaces over B0 (or use relative Hilbert schemes
and their universal subschemes). Allow finite signed expressions,
clear rational denominators, and use pairs of effective cycles
with integer coefficients. All such expressions are covered by
countably many projective parameter spaces over B0. Pass to their
finitely many irreducible components for each profile. On a
connected parameter component the pairing of the cycle class on
the smooth fiber with the flat class γ_b is locally constant:
Betti cycle class in a smooth proper family is compatible with
continuous specialization, and the integer/rational pairing is
unchanged along a path. One can equivalently stratify the Chow
families and take component closures; proper specialization of
cycles keeps the pairing. Retain only components with nonzero
pairing. Their proper images are closed algebraic subsets of B0.
By Step A these images cover B0 (it suffices that they cover very
general b). An irreducible complex algebraic variety cannot be a
countable union of proper closed algebraic subsets; for example
use Baire on a nonempty analytic open in its smooth locus.
Some source component therefore dominates B0.

Choose an integral subvariety of that component generically finite
and dominant over B0. This is obtained by cutting a relative
projective embedding with as many sufficiently general hyperplanes
as the generic fiber dimension, keeping a dominating component.
Over a smaller nonempty open it is finite of some degree d>0.
Pull back the universal cycles to that multisection and properly
push them to f^−1(B0), after this shrinking, dividing by d and
by the fixed cycle denominator. More explicitly the universal
family is a cycle on X'×_(P^r) T where T is the multisection;
its generic-dimensional components over T have dimension
r+p=n−p. The projection is proper on the finite open. Take their
closures in X', giving an actual codimension-p rational cycle Z'.
For a general smooth fiber the restriction of this cycle is the
normalized sum of the chosen fiber cycles, with the same nonzero
pairing (constant on the dominating component). Hence

    c = ∫_(W_b) γ_b cl(Z'|W_b) ≠ 0.

If the parameter components were selected by equality to γ_b
rather than by its period, the same construction gives the exact
fiber equality cl(Z'|W_b)=γ_b on a general fiber. This argument
uses middle sources on very general fibers, not just at one
special b. It does not assert that a single cycle on an arbitrary
special fiber deforms whenever its Hodge class stays flat.

**Step D: return to X exactly in codimension p.** Set Z=π_*Z',
an actual codimension-p cycle (components contracted by π push
to zero). The projection formula and Step B give

    ∫_X h^r γ cl(Z)
      = ∫_(X') π^*h^r π^*γ cl(Z')
      = ∫_(X') f^*c1(O(1))^r π^*γ cl(Z')
      = ∫_(W_b) γ_b cl(Z'|W_b)
      = c ≠ 0.

The second equality follows by expanding π^*h=f^*h_B+[E]:
every term containing E is killed by π^*γ [E]=0. The third is
the fiber Gysin formula, since h_B^r is the point class on P^r.
The true geometric output has codimension p on X, not the
codimension n−p complementary source that would result from
merely pushing one cycle on one slice W_b. This is why spread
was needed. No hard Lefschetz inverse has been declared
algebraic.

If exact fiber equality was selected, the same formula with any
primitive β in place of γ gives

    ∫_X h^r β cl(Z) = ∫_(W_b) β|W_b γ_b = ∫_X h^r β γ.

Thus the primitive Hodge projection of cl(Z) is exactly γ by
nondegeneracy of the primitive pairing. The difference lies in
h Hdg^(p−1)(X), which has a rational algebraic representative
by the lower-codimension hypothesis. Subtract it to return an
EXACT algebraic representative of γ on X. Alternatively the
nonzero-period form suffices for every annihilator of the
primitive algebraic span, and proves the same full span. This
establishes the theorem for n≥2p.

**Step E: n<2p.** For p≤n choose a smooth ample divisor D.
The Gysin H^(2p−2)(D)→H^(2p)(X) is surjective, dual to weak
Lefschetz injection in complementary degree 2n−2p≤n−1.
By polarizability and semisimplicity, a rational Hodge class
in the image has a rational Hodge preimage of codimension p−1
on D (taking the Tate shift into account). Use the assumed
lower-codimension source theorem there and push its cycle to X.
For p>n the class is zero. This establishes all dimensions.

Starting with codimension one (Lefschetz (1,1)), Steps A–E are a
valid universal codimension induction if the middle localization
input is established for each p. The zero, top and disconnected
cases follow componentwise. Use the same-X strict converse to
construct the original individually realized GST word and seed
from the resulting sources (including complementary probes),
then apply GSTHodgeProofSpine.stage2G_of_GST. This closes the
previous circularity of middle source extraction through a
projective carry, WITHOUT claiming the still-unproved middle
localization input has been supplied by global affine control.

## 11. Exact universal GST word algebra on the genuine relative topology

The modular group result has an even more direct GST-style
strengthening over Q. This concerns actual topological monodromy
operators on (X,D), not formal wave matrices. Let t_i=(a_i,v_i)
be the finite connected spanning packet S of §3, and set

    N_i = ε_i^−1(g_i−Id) = t_i ⊗ φ_i,
    φ_i(x,w)=<w,v_i>.

Every N_i is the rational difference of two actual topological
monodromy words. For ANY path i_0,...,i_s in the connected
nonorthogonality graph, direct multiplication gives

    N_(i_0)...N_(i_s)
      = ( ∏_(j=0)^(s−1) <v_(i_(j+1)),v_(i_j)> )
          t_(i_0) ⊗ φ_(i_s).

The coefficient is nonzero, including the empty product for a
path of length zero. Divide by it to get the rank-one operator
between ANY two vertices. The t_i span all of E and the φ_i span
the dual V* (extended by zero on P). Thus these rank-one products
span the entire space Hom(V,E), viewed as endomorphisms factoring
through E→V. The exact rational algebra generated by the actual
relative monodromies is therefore

    Q Id + Hom(V,E) ⊂ End(E).

Containment in the reverse direction holds since each monodromy
fixes P pointwise, so every rational combination of products acts
on P by a scalar identity; subtracting that scalar Id kills P
and hence factors through V. If P=0 the assertion simply gives
End(V). The word length required for each rank-one term is at
most one plus the graph diameter. Only finitely many actual
meridians from S are used; expanding each product of differences
gives an explicit rational combination of genuine monodromy
words. In particular for ANY prescribed p_0∈P and ANY nonzero
v_0∈V, choose φ(v_0)=1. The operator B=p_0⊗φ is such a word,
obeys B²=0, and Id+B fixes P, induces identity on V, and sends
any lift of v_0 to itself plus p_0. This produces an exact
universal topological pure translation by the original GST
finite rational-word mechanism, not merely one modulo q or in
a Zariski closure. It does NOT assert that this rational sum is
one single discrete monodromy element.

In particular choose a primitive homology class p_0 whose
pairing with a prescribed nonzero primitive Hodge α is nonzero.
The relative GST translation reaches it on every original X.
An analogous statement with algebraic cycle correspondences
would already require geometric source realization: the
meridians act by topological Picard–Lefschetz transport and the
thimbles are real relative chains, not native Chow cycles.
Section 8A proves that even EXACT global relative word control
cannot imply unrestricted localization (it also reaches
non-Hodge primitive p_0). The next decisive step is Hodge-aware
algebraic localization of these exact operators, not increasing
the length or rank of the GST word. This is an explicit
universal control theorem that preserves the intended topology
and all source/target types.

The inability to algebraize the pure translations on one smooth
pair admits an even sharper type check. The relative homology
extension has pure P of weight −n and V of weight −n+1. If
an endomorphism of mixed Hodge structures fixes P pointwise
and induces identity on V, its difference from Id factors
as V→P in the category of mixed Hodge structures. But
Hom_MHS(V,P)=0, by purity and different weights. So every
nonzero pure topological translation constructed above FAILS
to be a mixed-Hodge endomorphism of a fixed smooth pair.
A literal global algebraic correspondence of pairs inducing
that action is therefore impossible. The viable mechanism
must instead use the changed weights of an actual limiting
mixed Hodge structure or geometric source on the singular
fiber. This is not an obstruction to the conjecture, only
to a particular identification of topological and algebraic
GST words.

## 12. Checkpoints and tests

The finite-field calculation `universal-affine-thimble-check.wl`
uses faithful permutation actions of the relative transvection
generators on every vector of finite E. Wolfram GroupOrder
returned exact orders 1944, 75000 and 340122240, matching
q^(2gd+g²)∏_(i=1)^g(q^(2i)−1) for (q,g,d)=(3,1,2),(5,1,2),(3,2,2).
These are independent arithmetic fixtures, not asserted
hyperplanes of arbitrary X. The general theorem was proved
above by explicit transvection generation and the kernel
argument. The diagnostic Lean namespace GSTRelativeThimbleControl
in GSTSpecialCutDefectBudget checks the path scalar, nonzero
edge product, normalized endpoint and exceptional-power
identity, separately from the geometric proof. CI must be
checked on the commit actually containing this namespace.

## 13. Finite algebraic localization test, using the division cover

The modular criterion can be tested as a finite algebraic
morphism rather than by trying to identify arbitrary paths.
For a fixed nonzero integral primitive α, and a good odd
prime q, the affine torsor of lifts of α modulo q is a finite
local system over U with q^(dim V) elements. Section 4 proves
that its monodromy acts transitively, so the associated finite
cover of U is connected. By the complex Riemann existence
comparison for finite covers of a smooth quasi-projective
variety, it is a finite etale algebraic cover. If α is a Hodge
class, the torsor is also the topological q-division torsor
of its normal-function extension (working over primes where
the chosen integral lattice is valid). Topological existence
of this cover does not itself distinguish Hodge classes.
Normalize the whole projective B in this finite extension
of its function field, obtaining a finite algebraic map

    F_q : C_q → B.

At any s0∈B, a local monodromy fixed point in the torsor is
equivalent to at least one etale point of F_q above s0. To
check this, use a small contractible analytic ball N around
s0. Components of the finite etale cover over U∩N correspond
to the orbits of the local monodromy subgroup. A singleton
orbit gives a degree-one cover of U∩N, whose normal finite
extension over N is necessarily N itself (normality of the
smooth ball). This yields a point where F_q is a local
isomorphism. Conversely an etale point gives a degree-one
local branch, hence a fixed sheet. The assertion is about
an etale point, not just the number of distinct points of
the fiber, which can be misleading at singular strata.

Thus the explicit finite algebraic locus to investigate is

    T_q = B \ F_q((C_q)_etale).

It is constructible by Chevalley's theorem. Any point of T_q
is a detecting hyperplane for α mod q by §6. At a fixed m,
nonemptiness of T_q for arbitrarily large primes suffices
for rational detection by §7; at each p this would finish
the codimension induction of §10. This changes the proposed
localization operation from independent conjugation of
meridians to a well-defined scheme-theoretic test on a
finite map. It is not a proof of nonemptiness of T_q.

One must also avoid demanding more than fixed-point failure
inside this LOCAL group. In a four-dimensional symplectic
space take the mutually orthogonal vectors e1,e2,e1+e2 and
affine coefficients 0,0,1. Their fixed-point equations
are inconsistent. Yet the three rank-one symmetric matrices
corresponding to e1²,e2²,(e1+e2)² are linearly independent
over every odd prime field. The three commuting affine
transvections thus have no nontrivial pure translation in
their generated group: the exponents of a linear-identity
product must all vanish modulo q. This is a valid algebraic
local-packet model, not an assertion that such a packet is
realized by the original X. It shows the correct finite
cover test is no common fixed point, not presence of a
nonzero pure translation in one local group.

## 14. Verification receipt and self-audit

GitHub Actions run 47663318221 on
`e4598b8a36ec3d73b047c3d68ad852aa20122043` completed successfully.
The independent source diagnostics and proof-spine builds both
passed, including all four new kernel-checked lemmas:

* `GSTRelativeThimbleControl.pathAction_formula`,
* `GSTRelativeThimbleControl.pathCoeff_ne_zero`,
* `GSTRelativeThimbleControl.normalized_pathAction`,
* `GSTRelativeThimbleControl.primitive_spread_power`.

The first three depend only on `[propext, Classical.choice,
Quot.sound]`; the last only on `[propext]`. No project axiom or
sorryAx occurs. Run 28 failed before Lean because the already
existing ample-cover diagnostic file was missing from the stored
module inventory. Run 29 checked the corrected 1074-module
inventory (the active import cone is unchanged).

The independent Wolfram path check also returned
`{36, True, 6, 24, 3}`: all 36 ordered endpoint paths in the
rank-six E, rank-four V fixture satisfy the exact scalar product
identity, the normalized rank-one operator span has dimension
6×4=24, and the graph diameter is three. This verifies the
arithmetic example, not its realization by a particular X.

Self-audit of the mathematical derivation: the compact pencil
span uses the exceptional product classes to remove the
contribution of the complementary disk; the finite group proof
retains only finitely many lattice primes excluded by minors,
form degeneracy and graph edges. The same-X relative monodromy
and the local neighborhood pullback are topological, and the
finite coefficient argument uses complex algebraic families,
not Tate conjecture over finite fields. The spread theorem uses
actual fiber sources on a very general set, proper relative
cycle parameter spaces, and an actual generically finite
multisection to attain dimension n−p before pushdown. Its
exceptional vanishing is proved for the original primitive
class by weak Lefschetz on the projection base locus. These
classical geometric arguments are not formalized by the four
Lean arithmetic lemmas. The finite algebraic locus T_q is a
well-defined target, not a nonemptiness theorem for Hodge α.
The original unconditional universal GST theorem is not yet
established by this derivation.
