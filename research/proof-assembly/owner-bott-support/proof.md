# GST native finite-coefficient wave: Bott support birth and one-step landing
Base remote: 4f1730bec6c42a8019a12adfb21853fd3253515e.
Target: the unchanged all-variety canonical GSTHypothesis. The new
route uses the owner's prime jet, N-hole geometry, permanent original-
root ports and Worldtrace modular elimination, with a classical
comparison input only to CREATE a genuine higher cycle with finite
coefficients. It does not postulate an inverse motivic Bott element.

## 1. Actual algebraic birth of a complete high-twist receipt batch

Use the smooth original-root lift rho:C->X, B, C, the punctures t_i,
P=P^1 minus {t_i} and U=(B x P^1) minus union C x {t_i} from
owner-compressed-chamber. Let j:C x P -> U be the smooth closed
divisor. Write m=ell^nu, with ell prime and nu>=1. All varieties
are over C, and fix a primitive m-th root of unity to identify
étale twists with ordinary finite-coefficient singular cohomology.
Integral Hodge target letters x_i on X are free integral classes
(up to torsion), choose any integral lifts, and pull them back to C.

For q>=0 define actual groups of Bloch cycles with finite coefficients
(homology of the integral cycle complex tensored with Z/m):
    R_q(C) = CH^(p+q)(C,2q; Z/m)
    L_q(U) = CH^(p+q+2)(U,2q+1; Z/m).
Their motivic cohomological degrees are respectively 2p and
2p+3; the twists are p+q and p+q+2. The ordinary source stage
is q=0. There is no requirement at this point that a finite-
coefficient higher cycle lift to an integral higher cycle.

For EACH q, higher Chow localization for the punctures and
codimension-two purity give the actual boundary
    partial_q : L_q(U) -> direct sum_i R_q(C).
For i>0 let u_i(t)=(t-t_i)/(t-t_0), a regular unit on P.
For any tuple z_i in R_q with sum zero, define the actual
higher cycle class
    S_q(z) = sum_(i>0) j_* (z_i box {u_i}) in L_q(U).   (1)
This is a finite sum of ordinary products and a proper Gysin.
The residue of {u_i} is +1 at t_i, -1 at t_0; the
degree 2p of the root letter is even. Hence EXACTLY
    partial_q S_q(z) = z.                              (2)
All degrees: the unit adds (cohomological 1, twist 1,
higher index 1), the divisor Gysin adds (2,1,0),
and the codimension-two residue subtracts (3,2,1).
Equations (1)-(2) hold at the ACTUAL motivic groups,
including finite coefficients; no choice of an inverse
ordinary cycle map occurs.

Now take q=p. The root degree and twist are both 2p,
in the norm-residue / Beilinson--Lichtenbaum comparison range:
    H^(2p)_mot(C,Z/m(2p)) ≅ H^(2p)_et(C,mu_m^(tensor 2p)).
Over C the latter is finite-coefficient Betti cohomology by
the étale--singular comparison. These standard theorems apply
to smooth C and m invertible on it. Thus every pullback
rho^* x_i modulo m has an ACTUAL lift
    a_i in CH^(2p)(C,2p; Z/m).                         (3)
It need not be a rational ordinary algebraic cycle.

Choose r>=c+1 addresses for c letters. Take the nonwrapped
positive jets of orders r-1,...,r-c, and form their sum with
letters a_i:
    z = sum_i (T-I)^(r-i) deposit_0(a_i)
where i runs from 1 to c. T is the cyclic address shift.
The aggregate is zero, independently of coefficients.
S_p(z) is a genuine class in
    CH^(2p+2)(U,2p+1; Z/m).
Its terminal residues at r-1,...,r-c have the original
upper triangular unit matrix in the free integral Hodge
target basis, modulo m (after rho_*). This constructs
ONE ACTUAL MODULAR HIGHER-CYCLE BATCH for every smooth
original X, every p, every finite target basis, every
prime and every exponent. It is not merely a guessed
Betti class or a choice of preimage under an unproved
ordinary regulator surjectivity.

The owner finite-flat norm and pullback equations hold on
these cycles by Gysin base change and norm of the actual
puncture units. In particular (1) is additive and norm
compatible at every q. Formula (3) does not claim a lift
of the mod-m class to integral CH; no such lift is needed
when the final boundary is an ordinary cycle: at q=0,
    CH^p(C,0; Z/m) = CH^p(C)/m CH^p(C),
because the higher cycle complex is concentrated in
nonnegative homological degrees. Thus even a finite-
coefficient higher source NOT lifting integrally in L_0
has ordinary integral cycle representatives at its
terminal boundaries. The old modular determinant engine
then applies. This removes the earlier demand that the
entire higher source already be a rational higher cycle.

## 2. Bott descent as a finite physical grade operation

Let beta be the motivic Bott element in
H^0_mot(Spec C,Z/m(1)) associated with the chosen root of
unity; its étale realization is the twist identification
and is invertible after étale comparison. Multiplication
by beta gives
    R_q -> R_(q+1),   L_q -> L_(q+1).
It preserves Betti degree, adds one twist and adds two
to the higher index. Product, proper Gysin and localization
are natural for this operation, so (1)-(2) commute with it.
It is NOT assumed invertible on the motivic groups.
The direct signed packet is a retraction at every grade,
so merely enlarging cardinal depth cannot implement
a missing Bott division on the root.

For a fixed q, the cohomological image of the balanced
logarithmic wave at grade q has an exact source test:
all its terminal residue coordinates lie in the actual
image of R_q iff the full zero-charge residue tuple has
a genuine S_q preimage. For the implication to the full
tuple, choose lifts for all unbalanced coordinates and
take their negative sum for the balancing coordinate.
If the étale wave is specified modulo m, construction
(1) gives the identical product class at that grade.
This is a section on balanced PACKETS, not an assertion
that the entire L_q is exhausted.

The old rational logarithmic source is q=0. The present
construction guarantees q=p. There is a new route which
needs only q=1 for arbitrary X and, at the FIRST genuine
obstruction, only q=p-1. We prove this next without an
inverse Bott axiom or an algebraic Hodge projector.

## 3. Actual projection support of a finite-coefficient higher cycle

Let Y be any smooth projective n-fold, and let
    z in CH^(p+q)(Y,2q; Z/m).
Choose a representative in the finite-coefficient Bloch
complex: a finite chain of codimension p+q subvarieties
in Y x Delta^(2q), with compatible faces; it is a cycle
modulo m. Each top-dimensional chain component has
dimension n-p+q. Let Z be the union of the closures of
their images in Y. This is an ACTUAL closed subvariety
of dimension <=n-p+q, even if the projection of the
open simplex was not proper. The chain restricts
literally to zero on Y minus Z, so its étale/Betti class
in H^(2p)(Y,Z/m) has zero restriction there.
By the cohomology localization long exact sequence,
it has a preimage
    s in H_Z^(2p)(Y,Z/m).                             (4)
This is an integral-support Hodge-theoretic route,
not a claim that the mod-m cohomological support
preimage is itself a motivic cycle.

For q=1 the support dimension is at most n-p+1, so
a characteristic-zero Hodge class in the RATIONAL image
of this support can be produced from divisors. More
generally q<p gives a genuinely lower-dimensional
support with source grades <=q, as proved below.

## 4. Rational support theorem (actual cycle return)

Fix any closed projective Z in smooth projective Y.
Write W_Z for the image of
    H_Z^(2p)(Y,Q) -> H^(2p)(Y,Q).
It is a rational sub-Hodge structure (with the
appropriate Tate twist). Suppose dim Z<=n-p+q.

We show that EVERY Hodge vector in W_Z has a native
cycle if rational Hodge classes of codimension <=q
are algebraic on the smooth projective resolutions
of strata of Z. For q=1 this uses only degree zero
and Lefschetz (1,1), unconditionally.

Indeed, by Poincare duality with supports W_Z is the
image of proper pushforward from homology H_k(Z,Q)
where k=2(n-p). We give the exact reason singular
support causes no problem OVER Q. Take a disjoint
resolution of the irreducible components of Z, an
isomorphism away from a lower-dimensional closed
subset S. Call the resolution Ztilde and inverse
image of S, E. The proper modification exact sequence
of mixed Hodge structures contains
    H_k(Ztilde,Q) + H_k(S,Q) -> H_k(Z,Q)
                          -> H_(k-1)(E,Q).
The proper E has homology weights >=-(k-1)>-k.
Strictness of weights implies W_(-k) H_k(Z) is
generated by the corresponding piece from Ztilde
and S. Iterating on dim S gives finitely many
smooth projective varieties W_i with proper maps to
Z and dimensions d_i<=dim Z, whose H_k generates
that lowest-weight part. Properness of Z and target Y
plus strictness show that the image in the pure
H_k(Y) of weight -k is exactly the image of that
lowest-weight part. Equivalently one may use the
proper hyperresolution weight spectral sequence.
No resolution surjectivity is asserted with finite
coefficients or integral coefficients.

By duality on W_i, H_k(W_i) vanishes if d_i<n-p;
otherwise it is identified, with the fixed duality
twist, with
    H^(2(d_i-n+p))(W_i,Q).
The integer d_i-n+p is between 0 and q. The resulting
sum of pushforward maps is a map of polarizable pure
rational Hodge structures after the standard twists.
By their semisimplicity, a rational Tate target in
the image lifts to rational Tate vectors in this
direct sum. In codim zero they are fundamental
classes, in codim one divisors by Lefschetz (1,1);
for q>1 use the stated lower-grade or lower-dimension
input. Actual proper pushforwards of these cycles
therefore give the original rational support class.

This argument works also with a subsequent proper map
rho:Y=C->X between smooth projective n-folds. It
produces sources on X for every Tate vector in the
rational image rho_* W_Z, since one applies the
same finite sum of resolution maps composed with rho.
There is no change of original target. In particular
no projection onto a transcendental Hodge subspace is
being asserted to be a geometric correspondence.

## 5. One FIXED Hodge projection; support torsion with no bounded
cycle degree or common support

The previous step is rational. We now derive a precise
finite-coefficient landing without assuming that a modular
support preimage lifts integrally.

Let V=H^(2p)(X,Q)(p), a polarizable rational pure Hodge
structure of weight zero. Let H=Hom_MHS(Q(0),V) be its
rational Tate subspace, identified with its image in V.
Semisimplicity of pure polarizable Hodge structures gives
the unique isotypic projection P:V->H along the sum of
non-Tate simple factors. This is a rational Hodge morphism,
NOT an alleged algebraic projector. For any sub-Hodge
structure W of V, P(W) is contained in W: decompose W
into its Tate and non-Tate simple factors, whose inclusions
are Hodge morphisms, and P kills the latter. In particular
this works simultaneously for ALL varying support images
rho_* W_Z, not only a fixed support.

Let L=H^(2p)(X,Z)/tors, embedded in rational cohomology,
and L_H=L intersect H (saturated). Choose a positive
integer D so that
    P_D = D P : L -> L_H
is integral. D depends ONLY on X and its grade, never
on a support or a modulus. Fix any integral basis of L_H
and lift those free classes to actual integer cohomology.

Suppose a terminal higher residue z at grade q is a
modulo ell^nu class on C with Betti image rho^*x mod
ell^nu (or any target column of the unit jet matrix).
By section 3, its class has a support lift s in
H_Z^(2p)(C,Z/ell^nu). In the exact coefficient sequence,
    H_Z^(2p)(C,Z) -> H_Z^(2p)(C,Z/ell^nu)
                  --delta--> H_Z^(2p+1)(C,Z)[ell^nu],
let t be any integer with ell^t delta(s)=0.
This is the SPECIFIC Bockstein torsion budget, not
necessarily the exponent of the entire support group.
If ell^t kills the support torsion group it certainly
kills delta(s). Then ell^t s has an integral support
lift a by exactness. Push a to H^(2p)(C,Z) and then
via rho_* to H^(2p)(X,Z), giving an integral class b.
Compatibility of the coefficient reduction, the support
map, and rho_* shows
    b = ell^t x + ell^nu e                            (5)
in the free Betti lattice L for some e in L. The first
equality is modulo ell^nu in actual cohomology, and
the coefficient long exact sequence gives exactly
kernel ell^nu H^(2p)(X,Z). Passing to L preserves (5);
there is no torsion-free assumption on X.

Now apply P_D, numerically and only on the Betti lattice:
    P_D b = D ell^t x + ell^nu P_D e.                 (6)
By preservation of the actual support image, P_D b
belongs to the rational support Hodge sector and hence
has an actual rational cycle representative on X
by section 4. The integer coordinates of P_D b are in
L_H. Write D=ell^v d with ell not dividing d.
If
    nu > t + v_ell(D),                                (7)
divide (6) by ell^(t+v); this is permitted on the
RATIONAL Chow cycle, not on the modular higher cycle.
The coordinates are integral after the division and
congruent to d*x modulo ell. A positive budget of one
digit survives. This is the owner's Worldtrace carry
and prime-native elimination, with a completely
specified geometric source construction.

For a whole batch, supports Z_j, lifts s_j, moduli
nu_j and torsion exponents t_j may all differ. The
one universal D works. If each column satisfies (7),
the normalized actual read columns reduce modulo ell
to d times the original upper triangular unit
terminal matrix. Since d is an ell-unit, the rational
matrix is invertible (ordinary modular determinant),
and every original Hodge target has an ACTUAL cycle.
No common support, bounded degree of cycles, or bounded
coefficients across addresses is required. One can take
a residual quotient by an already native rational Tate
sector; use its saturated lattice and corresponding
fixed integral denominator. The result on the full
basis avoids any quotient ambiguity.

The Lean companion checks the two exact-sequence
carry lemmas, then the prime-power scaled determinant
compiler. The geometric support and pure Hodge
semisimplicity above are mathematical inputs/derivations,
not formalized in Lean.

## 6. First-obstruction acceleration: ONE Bott step

For arbitrary X, q=1 terminal residues plus the torsion
test (7) suffice unconditionally, by the degree-two
support source theorem. At a hypothetical first
universal source obstruction, take the least positive
codimension p among all smooth projective varieties
with a missing Hodge class (or take the least dimension,
and a missing grade there). In the former case all
lower codimensions are source-complete by minimality;
in the latter all smaller-dimensional smooth projective
varieties are source-complete.

In either reading, at q=p-1 every projection support
has dimension <=n-1 and the smooth resolution source
grade is <=p-1. Therefore the required rational source
support theorem follows from minimality, NOT from an
assumption of source completeness on the original X.
This gives the following precise sufficient step:
    q=p (unconditional comparison birth)
      -> q=p-1 (ONE Bott degree lower, still genuine
                 finite-coefficient higher cycles)
      -> torsion-budget landing (7)
      -> original X sources -> unchanged strict compiler.
In degree p=1 there is no obstruction by Lefschetz (1,1).
In the first unresolved p=2 case the terminal group at
q=p-1 is CH^3(C,2;Z/m); the log carrier group is
CH^5(U,3;Z/m). The guaranteed comparison source is
CH^6(U,5;Z/m). Thus only one Bott degree needs to be
removed, not two or three, and no ordinary higher
regulator surjectivity is needed at the landing stage.

We do not prove that the one-degree descent or its
torsion inequality always holds. Doing so even at
a first obstruction would contradict its existence
and close the unchanged universal target. This is
an actual modular source birth at the comparison
grade and a new sufficient landing mechanism using
finite-degree projection support, not an unconditional
proof of the desired final statement.

## 7. Fixed support / bounded support profile consequence

If one has such matching q=p-1 (or q=1) receipts for
unbounded exponents of one prime and the actual
projection supports belong to a single bounded
algebraic family in a fixed projective embedding,
the necessary support torsion is uniformly bounded:
a finite algebraic stratification of the family of pairs
(Y,Z) has topologically locally trivial fibers
(Whitney stratification and the proper stratified
isotopy theorem); compact algebraic fibers have finite
CW type. Thus the integral support cohomology groups
have finitely many possible finitely generated torsion
groups. The torsion budget is eventually <nu-v_ell(D).
The same holds if the supports come from finitely many
specified closed subsets. Finite support here means only
the union of projection images in Y, NOT higher Chow
cycle degrees, number of terms, or coefficients. This
is another owner cardinal/Worldtrace regularity route,
and the stated family bound is an additional input.

In particular, if a first obstruction persists,
any arbitrarily accurate q=p-1 modular lift with its
target receipt must either have support torsion exponent
as large as its modulus budget (up to the fixed v),
or fail the residue condition. A uniform bound on
the geometric projections, not on the artificial
cardinal depth, would be enough to finish that obstruction.
