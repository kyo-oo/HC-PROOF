# The actual logarithmic GST wave on a fixed-dimensional smooth open chart

Same base as proof.md. This is an independent source route on the
new low-dimensional chamber. It is not the prior singular affine
double equipped with a class map *defined* by an inverse boundary:
here the relevant higher class is the ordinary Betti realization
of Bloch higher Chow groups on an actual SMOOTH rational open.
The root class has a canonical Tate lift, with no mixed-extension
condition left, so one can target a precisely identified regulator
image instead of an entire unknown carrier Hodge space.

## 1. Smooth open and precise homological degree

Use the same B, smooth divisor C, rho:C->X, and r>=2
addresses t_i from proof.md. Put
    A=B x P^1,
    F=disjoint union C x {t_i},
    U=A minus F,
    P=P^1 minus {t_i},
    j:C x P -> U.
The open U is smooth rational of dimension n+2. Its closed
subvariety C x P inside U is a smooth Cartier divisor.
For p>=0 the localization sequence for the codimension-two
center F, in usual rational Betti cohomology and MHS, contains
    H^(2p+3)(A,Q(p+2)) -> H^(2p+3)(U,Q(p+2))
      --boundary_B--> direct sum_i H^(2p)(C,Q(p))
      -> H^(2p+4)(A,Q(p+2)).                         (8)
Purity for the centers supplies the degree-four and twist-two
shift. The smooth divisor Gysin j_* has degree two and twist one.

The first group in (8) is pure of weight -1 after twisting.
Consequently the boundary is injective on rational Tate vectors,
where a Tate vector means an actual morphism of MHS
Q(0)->H^(2p+3)(U,Q(p+2)), rather than just a vector in a single
graded weight quotient. Indeed the kernel is an image of a
pure weight -1 structure, so has no nonzero such morphism.
This removes the potential ambiguity in the Hodge lift used below.

## 2. An explicit canonical logarithmic lift of every zero-charge packet

For i>0 define a unit on P,
    u_i(t)=(t-t_i)/(t-t_0).
It extends as a nonvanishing regular function at infinity and
has divisor [t_i]-[t_0] on P^1. Its ordinary degree-one Betti
class eta_i in H^1(P,Q(1)) is defined by pulling the canonical
generator back from G_m (the dlog/(2 pi i) normalization);
its residues at all addresses are exactly that signed unit pair.

Take any rational Hodge tuple w_i on C in codimension p with
sum_i w_i=0. Define the actual class
    gamma(w)=sum_(i>0) j_*(w_i box eta_i)
              in H^(2p+3)(U,Q(p+2)).                 (9)
Each factor w_i is a morphism of MHS from Q(0) after its
weight-p twist, and eta_i is a morphism after its twist;
cup product and the twisted Gysin are morphisms of MHS.
Thus (9) is an ACTUAL rational Tate vector, not merely a
graded-weight target. By naturality of localization with
the proper Gysin of the closed divisor C x P and its
compactification C x P^1, the codimension-two boundary
is the ordinary puncture residue on the second factor:
    boundary_B gamma(w) = (w_0,...,w_(r-1)).          (10)
The sign convention is chosen so a positive zero of u_i
has residue +1, and w_i has even original cohomology degree.
Transitivity of the divisor Gysin and the codimension-two
purity gives this identity on the actual pair. In particular
it does not rely on a degeneration or an arbitrary splitting
of a mixed Hodge extension.

Every zero-charge tuple is thus represented by the UNIQUE
Tate lift with those residues, by section 1. The source
target on the smooth open is exact, before any source on
C has been produced.

For the owner jet of order k, 1<=k<r, and one alpha on C, put
    m_i=(-1)^(k-i) choose(k,i) for 0<=i<=k, and zero otherwise.
Since sum_i m_i=0, the Laurent rational function
    u_k(t)=prod_i (t-t_i)^(m_i)
is an actual unit on P, regular and nonzero at infinity.
Then
    gamma(J_k)=j_*(alpha box [u_k]),                   (11)
whose boundary at the terminal address k is alpha with
coefficient ONE. The binomial coefficients arise from
the physical cyclic finite difference, not an imposed
source cycle. The logarithmic unit is independent of alpha.
For trace-zero packets of a finite quotient, repeat this
construction with one balancing address per residue fiber;
the total divisor in each fiber sums to zero.

## 3. Native higher source equivalence, no inverse cycle map

Bloch higher Chow localization for the same closed center F
contains
    CH^(p+2)(U,1)_Q --boundary_alg-->
       direct sum_i CH^p(C)_Q -> CH^(p+2)(A)_Q.       (12)
The ordinary higher Betti realization (the Betti edge of
the usual higher-cycle regulator) is natural for Gysin,
products and localization, with output
H^(2p+3)(U,Q(p+2)) in the Tate-vector part. These are the
standard higher Chow localization and Betti realization
theorems; no claimed new surjectivity result for this
regulator is being used. In particular its boundary maps
commute with the ordinary cycle class maps in (8),(12).

If every w_i has an actual algebraic representative on C,
choose z_i for i>0 and set z_0=-sum_(i>0) z_i. On C x P,
form the actual higher Chow cycle
    sum_(i>0) z_i box {u_i} in CH^(p+1)(C x P,1)_Q,
where the unit class {u_i} lies in CH^1(P,1).
Push by the closed divisor j, to obtain an actual class in
CH^(p+2)(U,1)_Q with Betti realization exactly (9).
At cycle level its boundary is (z_i), sum zero on CH.
Concretely the representative is the signed finite
collection of rational functions u_i on the products of
the native cycles with P^1, whose nonzero divisors have
been removed from U; this is the owner's finite signed
geometric wave in Bloch's ordinary cycle complex.
The same construction with u_k works for an arbitrary
integer jet of an actual native alpha.

Conversely any genuine higher Chow class z on U whose
Betti realization equals (9) returns via the algebraic
boundary an actual cycle representative of every w_i on C,
by (10),(12). One exact unit residue suffices for its
specific target; other residues may be arbitrary when only
one root value is requested. Composing the read at k with
rho_* yields the original X source (if alpha was rho^*x,
then rho_*alpha=x). Primitive decomposition on C and
algebraic multiplication by K land in the unchanged original
GST all-weight goal as in proof.md.

Hence the following is an exact equivalence for any alpha
on C and any positive nonwrapped unit jet:
    alpha is algebraic
    iff gamma(J_k) is in the ordinary higher Betti image.
In contrast with the prior affine double suspension there
is no stipulated definition of a replacement class map here.
The explicit log Tate lift exists already, and the target
can ask for a genuine higher cycle only at one weak
residue, not full cohomological surjectivity.

## 4. Genuine source obstruction and next attack

The open U removes codimension-two holes from smooth
projective A. Its global regular units are constant:
by normality a regular function across the complement of
codimension at least two extends to A; on projective
connected A it is constant. In particular the logarithmic
wave is not a global unit of U multiplied by a known
ambient source. It is a genuine divisor-supported
Gysin of a unit on C x P. This explains why a naive
construction from the rational function field of A,
ignoring the support and localization boundary, fails.
The cycle-class map on U is not presumed full merely
because U is rational or smooth.

The ordinary cohomological degree is 2p+3 and twist p+2.
Thus the naive motivic/étale comparison inequality that
degree is at most twist fails by p+1. Cup product with
another logarithmic unit increments both by one, leaving
the difference unchanged. The explicit arithmetic test
does not exclude a new cycle mechanism outside this
range; it rules out treating cardinal depth or repeated
logarithmic units as a way to enter that range.

What remains is a concrete new source problem: produce an
ordinary higher Chow class on this smooth rational U
with one terminal residue matching the specified Tate
class, or establish the independent finite-cover primitive
defect bound (7) of proof.md. Both use actual original
geometry with exact return, not a relabeling of algebraic
cycles in the old source space. No claim of unrestricted
higher Betti image or unconditional GSTHypothesis is made.

## 5. Exact finite-flat norm D-fold on the smooth opens

For the same prime tower as proof.md let
    P_a=P^1 minus mu_(r_a), U_a=(B x P^1) minus (C x mu_(r_a)).
The power maps g_ab:(x,t)->(x,t^d), d=r_a/r_b, restrict to
finite flat maps U_a->U_b and C x P_a->C x P_b; the squares
with the divisor embeddings are Cartesian. The maps are
ramified at 0,infinity but étale at every removed puncture.
The ordinary higher Chow transfer and flat pullback (on the
actual open, not its field of constants) satisfy the Gysin
projection and base-change formulae. The corresponding
Betti maps have the same norm/trace compatibility.

For every puncture unit u_ij=(t-t_i)/(t-t_j), its actual
field norm, restricted as a unit of P_b, is
    N_ab u_ij=(s-t_i^d)/(s-t_j^d),   s=t^d.
This follows by factoring T^d-s: the leading signs cancel
between numerator and denominator. If both punctures lie
in the same quotient fiber, this norm is literally 1.
Pullback in the other direction gives the product of the d
unit pairs obtained by any bijection between the two fibers;
the product is independent of that pairing. At the level of
the residues these two maps are exactly the owner's
compression and expansion matrices:
    (g_ab*) gamma_a(w)=gamma_b(compress_ab w),
    g_ab^* gamma_b(v)=gamma_a(expand_ab v).
The equalities also follow from localization compatibility
and injectivity of the boundary on Tate vectors. They hold
for actual Tate vectors independently of the existence of
native cycle representatives. If the wave has an ordinary
higher Chow source, its norm and pullback have ordinary
higher Chow sources with precisely those residues.

At adjacent depth d=ell, for two punctures in the same
fiber, t_j=zeta t_i where zeta^ell=1, the unit (t-t_i)/
(t-t_j) is an explicit group coboundary in the rationalized
group of ACTUAL units of P_a. In fact
    v_i(t)=(t-t_i)^ell/(t^ell-t_i^ell)
is itself a unit on P_a, including at infinity. For sigma
acting by t->zeta^(-1)t, v_i/sigma(v_i)=u_ij^ell
(the ell-th power removes the root-of-unity factor).
Taking 1/ell of its unit class gives the asserted
coboundary without using a function with a pole at
infinity as if it were a unit on P_a.
Together with one chosen balancing puncture per fiber,
these generators describe the entire rational relative
trace-zero packet sector. Thus the mixed primitive fold
and the ordinary log fold have the same independent
relative address basis, but the logarithmic one occurs
on actual smooth opens with transfer and pullback, not
on a formal boundary replacement. The root class alpha is
not made algebraic merely by the norm-one identity.

For c independent residual root directions x_1,...,x_c
in a chosen rational quotient of a Hodge sector by an
already native subspace, select r>=c+1. Form the single
Tate wave obtained from the sum of positive prime jets
of orders r-1,r-2,...,r-c with the corresponding target
directions internally lifted to C. This actual Tate wave
exists by the explicit units, whether or not its target
directions have native sources. Read the c terminal
addresses r-1,...,r-c. Their coordinate matrix in the
root quotient is upper triangular with diagonal 1
by the nonwrapped binomial jet formula. It is enough
to obtain ONE actual higher Chow class whose terminal
residue coordinate matrix is integral and congruent
to this triangle modulo one prime, without matching
any other addresses or any cohomological component
of the proposed higher class. Its c ordinary residues,
followed by rho_*, are actual cycles. Rationally invert
the matrix and add the already native subspace to
receive every original target in the specified root
sector. This uses the existing GSTOwnerPrimeNativeBatch
native elimination; the new point is that the Tate wave,
the norm and weak terminal residues are actual geometric
objects of the same smooth open tower.
