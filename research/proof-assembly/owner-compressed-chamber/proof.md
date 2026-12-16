# Dimension-compressed GST primitive chamber of an arbitrary root
Base commit: 88782e5db4228c98378609b519b05e1f19189133.
Target: unchanged canonical GSTHypothesis, via actual sources in every
original weight and the branch's existing strict realized-word compiler.

The prior actual original-geometry subspace used dimension at least
2n+2. The following construction gives a second, smaller chart of
dimension n+2 with no growth as prime depth grows. It retains an
actual morphism back to the unchanged original X, exact primitive jets
in every lower-half grade, and *finite flat polarized quotient
morphisms*, rather than rational quotient correspondences. The old
literal embedded-root chart is retained; the compressed chart's
birational copy is not asserted to be the same scheme as X.

## 1. Make the same root arrive as a smooth divisor of a rational base

Let X be a smooth connected complex projective n-fold, n>=1
(the zero-dimensional case is already algebraic). Choose an ample
embedding of X in P^N, with N>n+1, and a general linear projection
to P^(n+1) from a disjoint center of dimension N-n-2.
The projection is finite onto its image H because its pullback
of O(1) is ample, hence no positive-dimensional projective fiber
can contain a curve. For a given secant line of distinct points,
the meeting condition on centers has codimension n+1; the pair
incidence has dimension at most 2n-(n+1)=n-1 in a general fiber
over the space of centers. Consequently the projection is
generically one-to-one and birational onto the integral
hypersurface H in characteristic zero. Thus X is exactly the
normalization of H (finite, birational and normal).

Use the same embedded resolution input as the branch's
gst-conic-involution-return.md section 3. A sequence of
smooth blowups of P^(n+1) of codimension at least two produces
a smooth projective rational B of dimension n+1, in which the
strict transform C of H is smooth. All nontrivial ambient
blowup centers have dimension <=n-1, simply by ambient
dimension; no special resolution center bound is assumed.
The proper birational morphism C->H factors through the
normalization X because C is smooth and normal. Write
    rho:C->X.
This is not merely a rational map. It satisfies
    rho_* rho^*=Id_X
on actual rational Chow groups and Betti groups by the degree-one
projection formula. In particular every target on X can be
deposited onto C, and every source obtained there reads back
to the precise original X.

The base B and C and their map rho are chosen ONCE, before
cardinal depth or a Hodge class is chosen. Their construction
uses only ordinary resolution and the above finite projection;
the owner original-root chart calculus continues to use the
same original class map, not a replacement hypothesis on C.

## 2. Actual codimension-two ports, fixed dimension

Fix a prime l; let r_a=l^a for a>=0, and t_i be the r_a-th
roots of unity indexed by i modulo r_a in P^1. Put
    A=B x P^1,
    Z_a=Bl_(disjoint union C x {t_i}) A,
    b_a:Z_a->A.
This is smooth projective rational of dimension n+2 (constant).
The centers are disjoint copies of C, of codimension TWO,
and each possesses the actual morphism rho to original X.
The normal bundle at every center is
    N=N_(C/B) + O_C.
For the exceptional divisor Q_i=P_C(N), put pi_i:Q_i->C,
j_i:Q_i->Z_a, h_i=c_1(O_Q_i(1)).
In both Chow and Betti define
    E_i=j_(i*) pi_i^*,   R_i=-pi_(i*) j_i^*.
They shift codimension by +1 and -1. Self-intersection gives
j_i^*j_(i*)=-h_i and pi_(i*)h_i=1, so
    R_i E_j=delta_ij id_C.
R_i b_a^*=0 (since pi_(i*)1=0). The actual original-root
deposits/readbacks are E_i rho^* and rho_* R_i, with
the SAME delta equation. In particular cycle-class naturality
returns an actual original-X cycle by rho_* R_i.

The blowup formula is exact in Chow and Hodge degrees:
    H^*(Z_a)=b_a^* H^*(B x P^1) + direct sum_i E_i H^(\*-2)(C).
The analogous Chow direct sum has precisely the same channels.
Writing D_V(t) for the rational Hodge/source-quotient dimensions,
    D_Z_a(t)=(1+t)D_B(t)+r_a t D_C(t).                 (1)
Since rho^* split-injects original defect, this in particular
gives D_Z_a^(p+1)>=r_a D_X^p for every p. The noise D_B is
independent of cardinal depth. We have lowered the geometric
dimension from at least 2n+2 in the old literal-root construction
to n+2, at the cost of using the birational root lift rho.
This is the smallest possible dimension for this particular
n-dimensional codimension-two blowup-port mechanism.

## 3. Exact degree-preserving polarization transport on signed rows

Write D=[C] in CH^1(B). Select one sufficiently ample A_0 in
Pic(B) and positive integer lambda_0 so that
    L_0=b_0^*(A_0+lambda_0 v)-Q_0
is ample on Z_0 and K=(A_0-D)|_C is ample on C; v is the
P^1 hyperplane class. Both hold by choosing A_0 and lambda_0
sufficiently positive (relative ampleness of -Q_0 for the
blowup, plus ampleness of A_0-D on B). Define
    L_a=b_a^*(A_0+r_a lambda_0 v)-sum_i Q_i.
Section 5 proves that L_a is an actual ample class for EVERY a
because it is the finite pullback of L_0. The original C
polarization K is the SAME at every depth.

For a letter z on C, j_i^* L_a=pi_i^*(A_0|_C)+h_i.
Let u_i:C->B x P^1 be the original center embedding.
The blowup excess formula gives
    b_a^* u_(i*) z = j_(i*)[(h_i+pi_i^*(D|_C)) pi_i^* z].
Indeed the rank-one excess bundle is pi_i^*N/O(-1)
with first Chern class pi_i^*c_1(N)+h_i.
Consequently, in Chow AND Betti,
    L_a E_i(z)=E_i(K z)+b_a^* u_(i*) z.                (2)
All u_(i*) z represent the SAME class in A, independently of i:
they are (C->B)_* z externally multiplied with a degree-one
point in P^1. All the points are rationally equivalent.
Therefore for a zero-charge tuple w=(w_i), sum_i w_i=0,
    L_a E(w)=E(K w),       E(w)=sum_i E_i(w_i).        (3)
This is exact, not equality modulo already algebraic classes.
Iterating, since K preserves the zero-charge relation,
    L_a^s E(w)=E(K^s w)                              (4)
for every s>=0. No inverse Lefschetz operation is used.

Now take p<=n/2 and let w_i be rational primitive Hodge classes
of codimension p on C relative to K, so
    K^(n-2p+1) w_i=0.
The auxiliary dimension is n+2 and the deposited grade is p+1,
whose primitive exponent is EXACTLY n-2p+1. Equations (3)-(4)
therefore give a genuine primitive Hodge class E(w) on Z_a,
not only a cohomological class modulo inherited Lefschetz
components. The owner primitive polarization, cardinal
augmentation, and D-fold geometry have the same physical
operator.

In particular for any primitive alpha on C and any positive
nonwrapped prime jet 1<=j<r_a, define
    J_j=(T-I)^j E_0(alpha),
where T is pushforward by the lifted actual automorphism
of B x P^1 given by multiplication of t by zeta_(r_a).
The tuple has sum zero, and each entry is an integer scalar
multiple of alpha. Thus J_j is primitive and has the unit
terminal receipt R_j J_j=alpha. If an actual cycle z represents
J_j on Z_a, rho_* R_j z is an actual original-X source of
rho_*alpha. This does not suppose that J_j is already algebraic.

## 4. Exact nontrivial primitive defect; a single-character test

The physical T fixes the ambient summand in the blowup
decomposition (including on CH, since P^1 automorphisms
act trivially on its Chow groups) and cyclically shifts
the exceptional addresses. For r>=2 the nontrivial rational
sector is the kernel of sum_{k=0}^{r-1} T^k. It is exactly
the zero-sum exceptional packet space, in Chow and Betti.
Since T preserves L, (4) and the separate reads show that
the genuine primitive rational Hodge subspace in this
sector is precisely
    Aug_r(Q) tensor PrimHdg_K^p(C),                  (5)
where Aug means tuples summing to zero. Its algebraic subspace
is precisely Aug_r(Q) tensor (PrimHdg_K^p(C) intersect
image cl_CH(C)). To see the converse at the cycle level,
choose a representative for each of r-1 entries and take the
negative sum for the final entry, yielding a native packet with
literal zero total on CH and the prescribed class.

Define d_C,p^prim as the dimension of the latter primitive
quotient (do not presume that Lefschetz projection of an
algebraic class is algebraic). Thus exactly
    D_Z_a^(p+1,prim,nontriv)=(r_a-1) d_C,p^prim.      (6)
In the rational cyclotomic sector Phi_d(T) for each divisor
d>1 of r_a, the same identity is phi(d) d_C,p^prim
by the regular cyclic representation, using the rational
polynomial projector onto that factor. The projector is
an actual rational linear combination of graph correspondences
on Z_a, and preserves the primitive and source sectors.
Hence one independent strict bound below phi(d), at ANY d>1,
is sufficient in that original primitive grade. The whole
primitive space can be arbitrarily large; only the indicated
observed sector needs the bound.

For an arbitrary rational Hodge target x on X, take rho^*x
and its classical Hodge Lefschetz decomposition on C under K.
Its primitive summands are rational Hodge classes, even
without asserting they are algebraic. A source on every
such primitive jet returns every primitive summand; multiply
by the algebraic K and sum, then apply rho_*. This gives the
UNCHANGED original x. Thus the original all-weight source
problem is equivalent to the nontrivial primitive source
problem for the dimension-compressed chambers.

The first possible original obstruction, in dimension n and
codimension p<=n/2 (by Hard Lefschetz reduction), has its
same ordinary p-th defect canonically captured by this
augmentation primitive sector. In fact under the premise
of algebraicity in all smaller dimensions, B is source
complete by the blowup formula, and rho:C->X induces an
isomorphism of all graded defects by weak factorization in
dimension n, whose nontrivial smooth centers have dimension
<n. If lower codimensions of n-folds are also complete,
d_C,p^prim=D_X^p, because Lefschetz multiplication of the
complete lower grades is algebraic and all Hodge classes
decompose as a primitive class plus a lower-degree multiple.
No unsupported algebraic projection is used.

In particular the hypothetical first middle obstruction on
an n=2p-fold is faithfully represented in the true primitive
middle of the rational (2p+2)-fold Z_a, with arbitrarily many
signed directions in that very same geometric dimension.
The branch's previous connected-ample split-conic route
gave a higher-dimensional primitive chamber. This construction
does not make its discriminant ample; it uses the actual
codimension-two blowup identity instead.

## 5. The prime-power quotients are actual finite flat polarized maps

For b<=a put d=r_a/r_b. The map
    u_ab:B x P^1 -> B x P^1,   (x,t) |-> (x,t^d)
is finite flat of degree d. The inverse image, scheme-theoretic,
of C x mu_(r_b) is exactly C x mu_(r_a); the power map is
étale on G_m and no center is at 0 or infinity. Since blowup
commutes with flat base change, the Cartesian square with b_a
and b_b defines a genuine finite flat morphism
    f_ab:Z_a -> Z_b
of degree d, with NO indeterminacy and NO need for any quotient
resolution. This is a stronger geometry than the earlier
projective diagonal-quotient chart. It is a cyclic Galois
quotient (over the free open; ramification only along the two
unchanged B-fibers over 0 and infinity). The quotient maps
compose exactly because the power maps do.

The pullback of total exceptional divisor is total exceptional
divisor; u_ab^*v=d v and u_ab^*A_0=A_0. Therefore
    f_ab^* L_b=L_a.
This proves ampleness and polarization compatibility at all
depths. Both f_ab^* and f_(ab*) commute with the relevant
multiplication maps by projection formula and naturality.
The dimensions and degrees are equal, so both transport
primitive classes exactly.

On the exceptional sector the formulas hold on actual Chow
and Betti:
    f_(ab*) E_i^a(z)=E_(i mod r_b)^b(z),
    f_ab^* E_j^b(z)=sum_(i mod r_b=j) E_i^a(z).
Each follows from the étale pullback over centers and the
isomorphisms of their normal/projective bundles. On the whole
carrier, f_* f^*=d Id and f^* f_*=sum_(g in deck) g_*
hold as correspondences. For the latter, the top-dimensional
cycle of the fiber product consists of the graphs of the deck
elements, generically reduced; finite flatness and the
projection formula give equality even with ramification.

The ordinary ambient summand is injectively mapped by f_*
(in each of its two B-grades the scalar is d or 1). Thus the
trace-zero Hodge space has no ambient component. Its entries
are exactly tuples with sum in each residue-class fiber zero.
The primitive intersection is computed by (4) on this
sector. The exact native trace-zero statement is again true:
choose all but one cycle letter in each fiber and assign its
last letter the negative sum. Therefore
    D_(Z_a,ker f_*,prim)^(p+1)
         =(r_a-r_b) d_C,p^prim.                       (7)
This isolates a new genuinely geometric finite-cover target:
prove an independent primitive NEW-source defect bound
strictly below r_a-r_b for one of these concrete maps.
For example b=0 the entire nontrivial primitive defect is
the new-source defect. The branch locus is just two copies
of the fixed B; in minimal original dimension those are
already source-complete. The map itself and the kernel
description do not require source completeness of B.

CRITICAL: the source-complete branch loci do not themselves
supply algebraic exceptional letters in the trace-zero
sector. Their cycle pushforwards, and pullbacks from the
coarser variety, are deck-invariant, so the trace-zero
projector annihilates them. This is why ordinary branch-cycle
counting alone cannot prove (7)'s strict bound. A new
primitive source from the étale region or relative cycles
is required. We do not assume the very bound we must prove.

## 6. Two distinct actual geometric maps at every prime step

Because mu_(r_b) is contained in mu_(r_a), there is ALSO
a proper birational blowdown
    g_ab:Z_a->Z_b,
obtained by adding the disjoint new centers to the old blowup.
Its pullback extends old exceptional packets by zero in the
new addresses; its pushforward restricts to old addresses.
Using the compatible cyclic indices of a,b, old j occupies
position d*j. This is different from the finite f_ab maps,
which compress by residue class and replicate.

The owner can use both in one D-fold, without conflating
them. On the coarse packet space with r=r_b, the two genuine
degree-zero correspondences
    S=f_(ab*) g_ab^*,      V=g_(ab*) f_ab^*
have exact coordinate actions, writing e_j(z)=E_j(z):
    S e_j(z)=e_(d*j mod r)(z),
    V e_j(z)=sum_(k: d*k mod r=j) e_k(z).
Both are actual signed/unsigned root-coordinate maps, with
the same original rho. S commutes with primitive multiplication
on zero-charge packets (it preserves zero-charge and K acts
entrywise). For adjacent steps d=l, S^b sends all coordinates
to address zero. On the zero-charge sector this is zero.
S is a genuine geometric realization of the owner's
locally nilpotent backwards observation at finite depth.

This S is the correspondence pushforward of the rational
power self-map of the coarse chamber resolved by the finer
one. It is NOT an actual finite surjective endomorphism of
Z_b: for p=0 the nonzero primitive class E_1(1)-E_0(1) already
lies in the augmentation sector and is killed by S^b.
The pushforward of a finite surjective self-map of a smooth
projective variety is invertible on rational cohomology
(f_* f^*=degree id and domain=codomain). Thus no such
endomorphism can realize S on the entire carrier. This
is a concrete, unconditional obstruction to silently
upgrading the D-fold word to a finite self-map in order
to infer residual vanishing.

The actual finite and birational maps together provide
physical primitive transport, persistence and cardinal
compression in the same fixed low dimension. They do not
by themselves produce a nonalgebraic source. The next
test is (7), in this much smaller geometric domain.

## 7. First middle obstruction: remove even the balancing-slot loss

Suppose n=2p>0 is the middle-degree dimension of a first
counterexample, so all smooth projective varieties of dimension
<n have full rational cycle-class image. Also suppose the
lower-degree Hodge classes on C in codimension p-1 are algebraic
(the first middle obstruction assumption; do not use this as
an unconditional fact). Since B is obtained from projective
space by blowups with centers of dimension <n, B is Hodge-source
complete. The Lefschetz decomposition on the middle Hodge space
of C is
    Hdg^p(C)=K Hdg^(p-1)(C) directsum Prim_K^p(C).
The first summand is algebraic by the assumption, so the
algebraic part splits accordingly. The primitive intersection
form is definite up to the single Hodge-Riemann sign. Thus if
there is a nonalgebraic primitive class, there is a nonzero
rational primitive alpha orthogonal to the entire algebraic
middle space, and that alpha is itself nonalgebraic.

Let i:C->B. For every complementary rational Hodge class beta
on B we have
    integral_B (i_*alpha) beta = integral_C alpha i^*beta =0.
Here beta is algebraic by the actual blowup induction on B.
The polarization pairing on its full rational Hodge component
is nondegenerate by Lefschetz decomposition and Hodge-Riemann.
Consequently i_*alpha=0 as a cohomology class (not only modulo
available classes). The Gysin projection formula now gives
    i_*(K^s alpha)=(A_0-[C])^s i_*alpha=0
for every s. The common ambient leakage term in (3)
vanishes on EACH of the addresses carrying alpha, without any
sum-zero balancing. In particular
    L_a E_i(alpha)=0
for every i in the middle case. The entire span of the r pure
coordinate packets is genuinely primitive. Its image in the
primitive source quotient has rank r, because the native
coordinate reads are independent and alpha is nonalgebraic.
For the entire rational orthogonal primitive defect sector
the rank is r times its dimension.

Thus at a first middle obstruction there is an actual primitive
r-fold amplification including the invariant sector, with no
loss of one address. This does not use an algebraic inverse
Lefschetz operator. It uses genuine lower-dimension completeness
on B and lower-degree source completeness on C, explicitly as
first-obstruction hypotheses; the argument must not be used to
infer either of those hypotheses from the carrier itself.

The companion Lean primitive_transport_of_gysin_kernel is the
abstract common-term cancellation for this stronger conclusion.
