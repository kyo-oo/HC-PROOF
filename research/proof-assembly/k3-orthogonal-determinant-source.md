# Primitive K3 determinant source: exact single-channel reduction
Base: a685332c0326aa41a2f5a411f887c0d533c20ad9.
Status: mathematical derivation, conditional only on the explicit Hodge-group
hypothesis below. The all-power criterion is an equivalence, not a solution of
the determinant source. No formal classical Hodge-group infrastructure is
claimed. This is an independent source route after the arbitrary-X strict
converse and primitive-middle reduction.

## 1. Canonical projector on an actual K3 surface
Let S be a smooth projective complex K3 surface. Put N=NS(S)_Q,
T=N^perp in H^2(S,Q), d=dim_Q T, and q the nondegenerate intersection form
restricted to T. Assume the Hodge group on T is SO(T,q). (The proof only uses
this explicit hypothesis, not a genericity or moduli claim.) The even
cohomology decomposes into algebraic Tate factors H^0, N, H^4, and T;
odd cohomology vanishes. Choose an actual point o and divisor basis D_i of N.
The inverse of the nondegenerate intersection matrix Q_N gives the
algebraic projector onto N:
    P_N = sum_(i,j) (Q_N^-1)_(ij) D_i x D_j.
Subtract P_N and the two point/fundamental Chow correspondences from the
diagonal to get P_T. Its canonical Betti action is the projector onto T,
and the cycle class of this correspondence is the inverse pairing tensor
q^-1 in T tensor T. All these statements use only Poincare duality,
Kunneth, and actual divisors/points; no Hodge conjecture premise.

## 2. The single exceptional source
Let t_1,...,t_d be any rational basis of T, and define
    epsilon = sum_(sigma in S_d) sign(sigma)
                 t_(sigma(1)) tensor ... tensor t_(sigma(d)).
It is nonzero, rational, and SO(T,q)-invariant (it transforms by det).
The tensor realizes by Kunneth a genuine rational Hodge class in
H^(2d)(S^d,Q), of type (d,d), since the Hodge group fixes it.
It is middle-primitive for any product polarization h=sum_i pr_i*h_i:
each h_i is in NS(S), hence h_i times any transcendental t_j is zero
as H^4(S,Q) is one-dimensional and its integral is q(h_i,t_j)=0.
In particular h epsilon=0. The exact self-pairing is
    integral_(S^d) epsilon cup epsilon = d! det(q(t_i,t_j)).
There is no odd Koszul sign, since the factors have degree two.
The formula follows by expanding both permutations and relabeling
one permutation relative to the other. It is nonzero, since q
is nondegenerate. The sign depends on the intersection convention.

## 3. Exact all-power equivalence
Claim:
  (a) original strict GST holds for every S^r and every codimension;
  (b) epsilon has an actual rational algebraic cycle representative on S^d;
  (c) there is an actual rational algebraic cycle Z of codimension d on S^d
      whose epsilon period integral cl(Z) epsilon is nonzero.
These are equivalent, using the arbitrary-X strict converse of the
integration branch.

(a)=> (b) is the original GST implication on S^d.
(b)=> (c) follows from the nonzero self-pairing.
(c)=> (b) is a source extraction, not an assumed algebraic projector onto
unknown classes: take the external product of P_T on all d factors, and
compose its correspondence with the rational signed average of permutation
graphs (1/d!) sum_sigma sign(sigma) Gamma_sigma. Its canonical action
on H^(2d)(S^d,Q) is the projection onto wedge^d T, a one-dimensional
rational subspace. The pairing is self-adjoint under these projector
operations, since P_T and the alternating average are self-transpose.
Thus applying this actual algebraic correspondence to Z produces
a class c epsilon, where
    c = (integral cl(Z) epsilon) / (d! det(q)).
The hypotheses give c a nonzero rational value. Divide the resulting
actual rational algebraic cycle by c. This proves (b).

It remains to show (b)=> (a) on EVERY power and weight. Hodge invariants
in arbitrary Kunneth summands are tensor invariants in k copies of T,
tensored with the known Tate factors. The classical first fundamental
theorem of orthogonal invariant theory says that SO invariants in
tensor powers of its standard representation are spanned by tensors
built from pair contractions and the alternating d-volume tensor,
using permutations. One may also derive this from the polynomial
FFT on k vector variables by restricting to multidegree (1,...,1),
identifying T and T* by q. Thus each tensor is a product of pair
tensors and volume tensors on disjoint slots (no repeated variables
in multidegree one). Products of pair tensors are external products
of P_T, followed by permutations of the factors. Each volume tensor
is the actual algebraic cycle from (b), also moved to its selected
slots. The remaining Tate slots are actual points, fundamental
classes and divisors. Hence every such invariant tensor has an
algebraic representative over C in the complexified rational cycle
span. Equality descends to Q by linear algebra because the
algebraic cycle span and the Hodge space are rational subspaces.
The strict converse then supplies the original GST word on each
S^r at every weight, without an automorphism-density hypothesis.

In particular all powers r<d satisfy strict GST unconditionally under
the explicit SO hypothesis: there are fewer than d transcendental slots,
so only pair tensors occur. Moreover every O-invariant Hodge part of
every power is already generated by diagonal/point/divisor cycles.
This is a theorem about all powers, not finite tests of a single weight.

## 4. Sharp obstruction to pair-only and projector-only arguments
Choose any rational reflection R of T: take a rational vector x with
q(x,x) nonzero and put R(v)=v-2 q(v,x)/q(x,x) x. It preserves q and
has determinant -1. Extend it by the identity on the algebraic Tate
factors. Every diagonal pairing tensor, divisor/point tensor, and every
product or permutation of them is fixed by R on the relevant tensor power.
Contractions using q also preserve that invariance. But
    R^tensor(d) epsilon = -epsilon.
Since epsilon is nonzero in characteristic zero, it cannot be in that
span. This rules out this specified construction, not algebraicity of
epsilon. The projector onto wedge^d T is an algebraic correspondence,
but an algebraic projector onto a Tate-shaped rational line is NOT an
algebraic vector in that line. In particular epsilon tensor epsilon
is algebraic already (the determinant of the pairings, up to rational
normalization); that does not imply epsilon is algebraic. This is the
same precise sign obstruction, not a defect of a numerical GST fold.

## 5. A genuine geometric transfer, with an attainable construction
Suppose an actual smooth projective Y admits a dominant generically
finite morphism f:Y->S, and every power Y^r has rational Hodge algebraicity.
For a Hodge class alpha on S^r pull it back by f^r, represent it by a
rational cycle on Y^r, and push it down divided by (deg f)^r. The
projection formula gives exactly alpha, since f^r_*[Y^r]=(deg f)^r[S^r].
In particular this explicitly produces epsilon. If Y is the blowup of
an abelian surface A at finitely many points and A has all-power
algebraicity (e.g. the earlier explicit full-symplectic or elliptic-product
families), Y has all-power algebraicity: the algebraic blowup motive
decomposition adds only finitely many Tate summands to A. Equivalently,
iterate the blowup cohomology decomposition in each product factor;
the exceptional divisor supplies the new (1,1) summand, so all Kunneth
summands are algebraic by the assumption on powers of A.
For the resolved Kummer construction Y=Bl_(A[2]) A, the lifted involution
has smooth quotient S=Km(A), and the actual finite degree-two quotient
morphism gives this transfer. This produces strict GST for all powers
of those Kummer surfaces directly, including their primitive determinant
whenever the explicit SO hypothesis holds. No rational map is silently
treated as a morphism.

## 6. Current proof boundary and next source attempt
For arbitrary projective K3 with the specified orthogonal Hodge group,
a new source need only have the ONE nonzero epsilon period (c).
The source cannot be constructed using only O-invariant contractions.
A possible independent route is an actual algebraic cycle family
spreading a determinant witness from a Kummer or other solved fiber
over the relevant oriented period base. Algebraicity at one special
fiber is not sufficient to conclude such a dominating family exists.
The exact primitive source problem remains open in this work, and a
solution for K3 powers alone would still not establish arbitrary-X GST.
Wolfram checks the determinant pairing and sign in ranks 2 through 5.
These finite checks are not used to prove the group-theoretic FFT.

## 7. Bounded-degree spread criterion for the missing source
A possible source mechanism is not to keep searching for more pairing
tensors, but to obtain an independently controlled family of actual
cycles with one nonzero determinant period. Here is an exact sufficient
condition, applicable also to any flat primitive class of any smooth
projective family.

Let f:X->B be a smooth projective family of relative dimension 2p,
with an algebraic relative polarization, over a smooth connected
irreducible complex algebraic base. Let alpha be a rational flat
section of R^(2p)f_*Q of type (p,p) in every fiber. (For the K3 determinant
use the d-fold fiber product, a fixed algebraic lattice N, and the finite
orientation cover on which the determinant of T is trivial. The rank
one determinant local system has monodromy in {+1,-1} because the cup
pairing is preserved.) Consider the actual primitive period
    L_b(Z) = integral_Xb alpha_b cup cl(Z)
on integral p-dimensional subvarieties of X_b.

Fix D. The set of b with some such Z of degree at most D and L_b(Z)!=0
is a Zariski closed subset of B, if one allows effective cycles of degree
at most D in place of integral subvarieties (these tests are equivalent,
as a nonzero sum has a nonzero integral component of no larger degree).
Indeed the relative Chow parameter spaces for p-cycles of each degree
1,...,D are projective over B and of finite type. Their connected
components are finite in number. On each connected component, the
cohomology class of the family of fiber cycles is locally constant
as a section of the pulled-back Betti local system; this is the usual
compatibility of cycle classes with continuous Chow families and
specializations. Pairing with the global flat alpha gives one constant
rational number. Therefore the union of components with nonzero value
is closed, and its proper image in B is closed. The degree bound is
important because it makes this a finite union.

Consequences:
(i) If a Zariski-dense set of fibers has a primitive witness of uniformly
bounded degree, one of those Chow components surjects onto B. Every
fiber then has an algebraic cycle with the nonzero period. In the K3
determinant setting the actual alternating correspondence extracts
epsilon on every fiber having the specified T; no variational Hodge
conjecture premise is needed for this implication.
(ii) Without a degree bound the witness locus is a countable union of
closed sets. If it contains a very general point (outside the countable
proper images), or is not contained in a countable union of proper
closed subvarieties, there is a dominating component and the same
conclusion holds.
(iii) Merely having countably many Zariski-dense solved special fibers
does NOT imply (i) or (ii): infinitely many proper closed sets can have
dense union. The unsupplied geometric input is either uniform degree
control on an independently dense family of determinant witnesses,
or a single dominating Chow component. Specialization of one Kummer
fiber alone is not that input.

This criterion is a new forward route into determinant source birth.
It does not prove a degree bound for K3 determinant cycles, density
of a specified set of suitable fibers, or the existence of a dominating
component. It gives an exact test of the additional geometry required.

## 8. Strengthened obstruction: even all self-morphism graphs preserve sign
Assume d>=3 and the same exact Hodge group SO(T,q). The standard complex
representation is irreducible, so End_HS(T)=Q by Schur's lemma and
rational descent. There are no Hodge maps from T to Tate factors or
vice versa (T has no Hodge-group fixed vectors). On X=S^r, extend a
rational reflection R of T identically on NS(S), H^0 and H^4 in each
factor, and act on the tensor product cohomology by that extension.
This is a graded algebra automorphism preserving the Poincare pairing:
on S the only nontrivial product of positive-degree generators is the
intersection form H^2 x H^2->H^4, which the reflection preserves, and
it fixes the top and unit classes. Tensoring preserves both facts.

For any actual algebraic self-morphism f:X->X, the pullback f* is a
rational Hodge morphism on H^2. By Kunneth,
    H^2(X,Q) = N^r direct_sum T^r.
It is block diagonal between the two summands. Its T block is a
matrix of rational scalars times id_T, since End_HS(T)=Q. The N block
commutes with R (R is identity there). Thus f* commutes with simultaneous
reflection on H^2. The cohomology ring of X is generated by H^2 and
the unit: for S the top class is a nonzero rational multiple of a
divisor square, and Kunneth gives the assertion for the product.
Multiplicativity of pullback extends commutation to every degree.
The cohomological proper pushforward f_* is the adjoint of f* for the
Poincare pairing, by the projection formula; reflection preserves
this pairing, hence f_* also commutes with reflection.

Consequently every finite rational word of actual self-morphism
graphs preserves reflection eigenchannels, independently of how
large or complicated the allowed morphism family is. In particular
no polynomial in such graph actions, nor any iterated GST fold
using them, produces the primitive determinant from a seed fixed
by reflection. This proves an actual-X obstruction to the graph-only
birth mechanism, stronger than the earlier pairing-tensor obstruction.
It does not rule out non-graph finite closed correspondence letters,
which already suffice after a new source by the strict converse.

For an especially concrete target, if NS(S)=Z h with primitive
polarization h^2=2g-2, then rank T=21 and its integral Gram determinant
has sign negative and absolute value 2g-2. Indeed H^2(S,Z) is a
unimodular lattice of signature (3,19); primitivity of h gives a vector
x with (x,h)=1, so H^2(S,Z)=T_Z direct_sum Z x as abelian groups.
The orthogonal component of x along h is h/(h,h). Taking the Schur
complement in the Gram determinant gives det H^2=det(T)/(h,h).
The unimodular determinant is -1, proving the assertion. Thus the
unscaled integral alternating tensor from an integral T basis has
the exact primitive middle self-period
    integral_(S^21) epsilon^2 = -21! (2g-2).
This formula is a nonzero target norm, not a construction of a cycle.
The selected exact SO group hypothesis must still be verified for the
surface under study; the lattice norm calculation only uses NS rank one.

## 9. Connection to the owner's alpha-marked infinity-control obstruction
The earlier original-X record
research/derivations/GST_20261112_alpha_marked_infinity_control_hodge_locus_and_source_obstructions.tex
proved that an arbitrary prescribed rational Hodge class may have an
isolated Hodge locus; changing the deformation parameter or projecting
back to type (p,p) does not preserve the rational target. The determinant
route avoids precisely this obstruction in the fixed-polarization K3
family. On the finite orientation cover, epsilon is a fixed nonzero
rational flat class, with Hodge type (d,d) identically. Indeed the Hodge
numbers of T are (1,d-2,1) in bidegrees (2,0),(1,1),(0,2), so their
top exterior product has type
    (2+(d-2)+0, 0+(d-2)+2) = (d,d).
The Kodaira-Spencer contraction obstruction O_epsilon therefore
vanishes on every tangent direction of that family, including at
special fibers where T gains rational (1,1) classes. We keep T defined
as the complement of the FIXED algebraic polarization lattice, not
the varying full Picard group. Thus the exact prescribed alpha remains
Hodge over a positive-dimensional parameter space, unlike the earlier
elliptic isolated-locus example. The remaining issue in this
particular deformation route is a dominating algebraic cycle family,
or the bounded-degree witness test of section 7, not preservation of
the Hodge type or the rational target.

## 10. Substantial extension of the owner's Hilbert-incidence theorem:
the SHARP triangular threshold

The existing October record
research/derivations/GST_K3_primitive_Chow_projector_and_nonsplit_quotient_source_2026-10-21.tex
sections 9 and 11 already proved pair-contraction algebraicity for S^r
with r<d and algebraicity for Hilbert scheme S^[n] with n<d. We retain
that construction and strengthen its actual source range using the
new determinant analysis, not merely rederive the earlier small-power
case.

Let S have the same exact SO(T,q) Hodge group. Set D=d(d+1)/2.
**Theorem.**
  (i) If 1<=n<D, every rational Hodge class, in EVERY codimension,
      on the actual smooth projective Hilbert scheme S^[n] is algebraic.
      The arbitrary-X strict converse then gives the original GST law.
  (ii) For every n>=D, the all-weight GST law on S^[n] is equivalent
       to existence of the determinant source epsilon on S^d.
Thus D is the sharp length at which this particular exceptional
Hodge channel survives the incidence symmetry. It is not a
counterexample to algebraicity at or above D.

Proof. Use the actual de Cataldo--Migliorini incidence motive
decomposition already established as external geometry in the October
record (11.2). For a partition lambda of n, write m_j for the multiplicity
of size j, ell=sum m_j, and s(lambda)=#{j:m_j>0}. The summand is the
permutation-invariant part of the smooth product S^ell under
G_lambda=product_j Sym(m_j), with Tate twist n-ell. Explicit algebraic
extraction and return correspondences identify the canonical Hodge
spaces and preserve actual rational Chow classes.

Consider a tensor Hodge class in the product. The SO FFT of section 3
gives pair tensors, Tate factors, and volume tensors. Two volume
factors may be eliminated using the determinant-of-pairings identity:
in orthonormal coordinates this is the usual product of two
Levi-Civita symbols as a determinant of Kronecker deltas, and an
arbitrary rational Gram matrix introduces only a nonzero scalar.
Consequently it suffices to examine (a) pair/Tate tensors, or
(b) a single epsilon on d disjoint slots, with pair/Tate tensors on
the other slots. Multidegree one ensures the d epsilon slots are not
used by any other factor. All cohomological degrees on S are even,
so transposing slots carries no Koszul sign.

If s(lambda)<d, two of the epsilon slots lie in the same block of
equal-sized partition parts. Their transposition tau belongs to
G_lambda. It negates that tensor, fixing every other tensor slot.
The finite averaging projector Av_lambda satisfies
Av_lambda tau=Av_lambda; hence Av_lambda applied to the tensor is
zero. This kills every type-(b) contribution. Type-(a) contributions
are genuine classes of products of P_T, divisors, points and
fundamental cycles. The permutation average is again an actual
rational algebraic cycle. By rational descent this generates the
whole rational Hodge space of the incidence summand, not just its
complex fixed space.

For any partition with s distinct positive sizes, n>=1+2+...+s.
Therefore n<D forces s(lambda)<d for every partition. Every incidence
summand is then algebraic by the preceding argument. Applying the
actual incidence return maps from the user's October formula (11.5)
to each rational cycle and summing proves (i), in all degrees and on
the ORIGINAL S^[n]. The strict converse supplies the exact GST
single word there.

For n>=D use the partition with d distinct sizes
    (1,2,...,d-1,d+n-D).
Its multiplicities are all 1 and ell=d. Thus its incidence summand
is the ENTIRE S^d motive with shift n-d, without symmetrization.
The nonzero epsilon in H^(2d)(S^d) becomes a nonzero Hodge class in
H^(2n)(S^[n]), the middle degree. If GST holds for S^[n], its original
implication gives an algebraic cycle representing that returned
class. The algebraic extraction correspondence of the same partition
pulls it back to epsilon, proving determinant source existence.
Conversely if epsilon is algebraic, section 3 produces every Hodge
class on every S^ell, and the actual incidence decomposition supplies
all weights for S^[n]. The original strict word follows by collision
recycling. This proves (ii).

Concrete rank-one-polarized K3 benchmark: d=21, D=231.
The older source range length n<=20 (complex dimension <=40) expands
to length n<=230, complex dimension <=460, under exactly the same
orthogonal Hodge-group hypothesis. No new geometric source assumption
enters this range. At n=231 the partition (1,2,...,21) exhibits the
first potentially missing determinant direction. This is an exact
symmetry improvement; it does not prove that direction algebraic.

## 11. Exact extension to products of Hilbert schemes
Let n_1,...,n_l be positive lengths, and put
    b(n)=floor((sqrt(8n+1)-1)/2),
    B=sum_i b(n_i).
For X=product_i S^[n_i] under the same SO hypothesis, the following is
an exact dichotomy:
  B<d: strict GST holds mathematically in all weights;
  B>=d: strict GST in all weights is equivalent to the determinant
        source epsilon on S^d.

Indeed the tensor product of the actual Hilbert-incidence motive
decompositions consists of independent permutation blocks indexed
by (factor i, part size j). The maximum number of distinct sizes
in a partition of n is b(n): the triangular lower bound is necessary,
and the partition (1,...,b-1,b+n-b(b+1)/2) attains it. Thus the total
number of independent blocks is at most B. The same transposition
argument of section 10 kills each single epsilon when B<d, and
pairings are actual algebraic sources. The product incidence
correspondences reconstruct the class on X, with correct Tate shifts.

When B>=d, choose the maximum-distinct-size partition in every
factor, with all multiplicities one. Their product incidence summand
is the full motive of S^B with an explicit Tate twist. Pull epsilon
back to S^B along projection onto its first d factors (unit on
the remaining slots). If X has all-weight algebraicity, the
incidence extraction returns an actual cycle for this pullback.
Cup on the remaining factors with actual point classes and push
to S^d; the degree is one and exactly epsilon returns. Conversely
the single determinant source produces all S^B and every other
incidence summand by the SO FFT theorem. Strict GST then follows by
the same exact original-X converse.

This is a uniform extension to products of Hilbert schemes in
arbitrary total dimensions under an explicit finite block budget;
it identifies the missing source even when all individual Hilbert
factors are below their own triangular threshold.
