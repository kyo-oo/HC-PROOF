# GST finite cyclic geometric quotient tower and cyclotomic source waves

Base 0d87ea56ae9c023f48a99e31c06a0900bc5340e5.
This is an additional actual finite-quotient comparison on the same
arbitrary-X geometry from proof.md, not only the comparison through
smooth resolutions. It combines the owner's finite group navigation,
worldtrace subgroup fusion and signed cardinal receipts with the
new primitive-open source quotient. No new geometric source axiom.

## 1. A real finite quotient tower

Use the lines convention on B=P_X(O+A), with bundle-valued homogeneous
coordinates a,b in O,A (and the common O(1) homogeneity). The m
distinct sections are b=z sigma a for z^m=1, so their product is

    s_m = b^m - sigma^m a^m.

The conic body is

    Y_m(A,sigma): uv=(b^m-sigma^m a^m)w^2,

in the projective bundle over B used in proof.md, with the first
coordinate in (O_B(1) tensor A)^m.

For k|m let r=m/k. The actual map of ruled bundles

    B(A) -> B(A^k),     [a:b] -> [a^k:b^k]

is finite flat of degree k: on either standard affine fiber chart,
after a local trivialization of A, it is the power map of one
coordinate, with free rank-k coordinate module over the target.
It is the finite quotient by the subgroup mu_k acting as b->z b.
The pullback of O_(B(A^k))(1) tensor A^k is (O_B(1) tensor A)^k.
Consequently Y_m is precisely the base change of

    Y_r(A^k,sigma^k):
          uv=(b'^r-(sigma^k)^r a'^r)w^2

along this finite map of ruled bundles. The induced finite flat
map of conic bodies Q_k is the mu_k quotient. Indeed formation of
invariants of a finite group in characteristic zero commutes with
this base change (the Reynolds projector splits the invariant
summand). These morphisms compose for divisors of m. In particular
the action of mu_m on Y_m is genuine, and every Q_(m/r) is its
proper finite subgroup quotient. No action on the original X
has been posited to be a new Chow operator; the action is over X.

The only new local issue for the quotient body is that sigma^k
vanishes nonreducedly along F. The proof of the grouped collision
extends to this case. Each section D_z remains a smooth copy of X
regardless of the derivative of sigma^k. The reduced common
intersection is still F. At a moving interior the restricted
old exceptional bundle over reduced F meets the next center
along its Cartier section. In the blowup chart
s_(i+1)=b_i c with sigma=0 its strict transform has c=0, and
the new exceptional divisor b_i=0 meets transversely with
multiplicity one. The signed edge formula (1) of proof.md retains
coefficient 1, not k. Contraction support, homology, and
dimension-indexed Chow cycles depend only on reduced loci.
No invocation of a normal-crossing property of the nonreduced
intersection is needed here. Thus the exact native and Tate
grouped decompositions in proof.md hold for these quotients,
with the same fixed open U=X\F.

## 2. Invariants and actual native cycles

For a finite group quotient Q:Y->Y/G with rational coefficients,
Q_* identifies the invariant rational homology with the homology
of Y/G. One proof is the invariant direct image of the constant
sheaf (finite fibers, exact averaging), followed by duality.
This preserves the mixed Hodge structures and hence their
lowest-weight rational Tate parts, including for singular bodies.

In this specific tower Q_k is finite flat, and on Chow groups

    Q_(k*) Q_k^* = k id,
    Q_k^* Q_(k*) = sum_(z in mu_k) z_*.

These are proper/flat cycle equalities with the usual multiplicities
also above ramification; the second can be checked at the generic
point of each cycle from the finite group orbit and its stabilizer.
Thus Q_* identifies invariant rational Chow with the quotient
Chow, and the class maps commute with proper push. Averaging
is exact, so the induced map identifies invariant source defects
with the quotient source defect. In particular no assumption of
universal algebraicity on the quotient chart is made.

Let D_m denote the degree-(p+1) source defect of Y_m. Write

    C_p(X) = delta^(p+1)(B) + delta^p(B) + delta^p(X),
    P_p(X) = dim Pi_p(X)

where Pi_p is the primitive-open quotient (10) of proof.md.
Projective-bundle decomposition makes C_p independent of the
positive tensor power of A. The exact grouped formula on
Y_r(A^(m/r),sigma^(m/r)) gives, for every r|m,

    dim (D_m)^(mu_(m/r)) = C_p(X)+(r-1) P_p(X).          (1)

Thus the genuine quotient tower observes a complete numerical
spectrum of one and the same source defect, not a freely
chosen linear family of rank assumptions.

## 3. Full rational cyclotomic wave law

Write T for the action of a primitive generator of mu_m.
T^m=1. Over Q, x^m-1 is a product of distinct irreducible
cyclotomic polynomials Phi_d for d|m. The primary
decomposition of this finite-dimensional rational representation
is

    D_m = direct_sum_(d|m) D_m[d],
    D_m[d] = ker Phi_d(T).

On the d-channel, T^r=1 iff d|r (otherwise T^r-1 is a unit).
Set R_d=dim D_m[d]. By (1),

    sum_(d|r) R_d = C_p(X)+(r-1) P_p(X)   (all r|m).     (2)

The arithmetic identity sum_(d|r) phi(d)=r implies that the
candidate R_1=C_p(X), R_d=phi(d)P_p(X) for d>1 satisfies
(2). It is unique by induction on the divisor order (subtract
all strict-divisor contributions from the sum). Hence

    D_m ~= D_m^mu_m
               + direct_sum_(1<d|m) Q(zeta_d)^(P_p(X)),  (3)

as rational cyclic modules, not a chosen cohomological basis.
This is an exact rational cardinal spectral law in fixed
complex dimension n+2. The rank multiplicity is the same
original primitive defect in every nontrivial character order.
Lean checks the divisor-lattice uniqueness, with the input
restricted to the divisors of the one actual m, in
GSTOwnerCyclotomicCollision.spectrum_unique.

The owner's graph navigation realization of these rational
projectors needs only signed subgroup norms. Define

    E_r = (r/m) sum_(j=0..m/r-1) T^(r j),
    P_d = sum_(r|d) mobius(d/r) E_r.

E_r is the actual normalized quotient average for mu_(m/r).
The divisor inversion shows that P_d is the identity on
D_m[d] and zero on every other channel; it is a signed
finite rational GST graph word assembled from deck graphs.
It acts by the identical formula on actual cycles and
cohomological classes, so projected native source classes
are exactly those from projected actual cycles. This uses
the branch's waveAverage_idempotent and weighted_norm laws.
The signed-average naturality and augmentation rank are also
checked directly in the new module.

## 4. One-channel native return target

For ANY nontrivial divisor d of an independently constructed
m, the exact defect estimate is

    dim D_m[d] = phi(d) * P_p(X).

Therefore

    dim D_m[d] < phi(d)  =>  Pi_p(X)=0.                  (4)

One need not prove source completeness of the entire singular
body, the trivial character, all other channels, the entire
lower interface, or even all nontrivial channels. A bound
strictly smaller than the degree of just one rational
character suffices in that weight. For a prime m, the one
nontrivial channel is the kernel of the average and has
dimension (m-1)P_p(X); augmentation_rank kernel-checks
this exact count as a consequence of the genuine ranks.
Then the graded return in GSTOwnerPrimitiveCollision
supplies original cycles from (4), starting from the
fundamental class and recursively multiplying actual divisors.

For example, choosing a prime character d>C+1 would suffice
if an independent bound C were established on that one
channel. This is a target-specific geometric and arithmetic
weakening of the previous all-body defect equality.
No such bound is obtained from the mere finite order of the
action or from rationality of the source subspace. Indeed
(3) demonstrates precisely why those two facts, on their own,
do not force P_p=0: a nonzero primitive defect would give
a perfectly consistent cyclotomic module of that dimension.
The augmentation is not assumed native just because its
local fiber lines are algebraic.

## 5. Exact status

The quotient comparisons, native-compatible invariant formula
and cyclic multiplicities are derived mathematically. Lean
checks the arithmetic and signed-wave laws, not a new
implementation of the schemes Y_m. The unrestricted source
existence on the primitive-open chart (or a one-channel small
defect bound) is not established. The original universal
GSTHypothesis and its canonical strict-land implication are
unchanged.
