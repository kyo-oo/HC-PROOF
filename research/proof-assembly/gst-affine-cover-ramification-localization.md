# W03/H06 — geometric intersection test on the affine monodromy cover

Base checkpoint 70ed353559211f8960f621e06108811e2f0ad3e9.
Continuation of universal-affine-thimble-control.md §13, not a
different GST hypothesis. The aim is to turn the already proved
GLOBAL affine group into a truly LOCAL obstruction on one actual
singular divisor. This gives a precise sufficient intersection
criterion on a finite algebraic cover, including a restriction
which any attempted universal ampleness proof must respect.

## 1. The no-fixed-sheet locus is algebraically closed

For a fixed high degree m, a fixed marked primitive target α
and a good odd prime q, let C_q->B_m be the normalization of
the projective parameter in the division cover of the smooth
hyperplane locus. The prior global affine monodromy theorem
makes the cover connected. Put

    T_q = B_m minus image((C_q)_etale).

The etale locus of a finite morphism is open. Restricted to
that locus the morphism is etale, hence OPEN. Its image is
therefore Zariski open, and T_q is Zariski closed, strengthening
the prior constructibility statement.

Every point in T_q gives a nonzero mod-q restriction of α to
the actual divisor by the neighborhood-pair argument. For
q outside the finite torsion and minor exceptions at this
fixed m, such a point gives rational restriction. No claim
of equality with the rational detector locus at arbitrary
singularities is made; the fixed-sheet implication can be
strict when an individual vanishing boundary is zero.

## 2. The actual Galois closure and the translation quotient

Let V=V_q denote the nondegenerate finite symplectic
vanishing space, A=V^* (identify with V by its symplectic
pairing), and G=A⋊Sp(V). Use the faithful affine action
on the target's q-division torsor. The prior global theorem
gives exactly this G for the nonzero target at every good q.
The finite Galois normalization Y->B_m in its splitting
cover is connected normal projective. Its linear quotient

    Y_0=Y/A -> B_m

is the normal Galois cover for the linear symplectic action,
independent of the choice of nonzero α. This is an actual
finite algebraic quotient, not an abstract group diagram.

For y∈Y over b∈B_m the stabilizer G_y is, up to conjugacy,
the image of local monodromy at b. Indeed the connected
components of the finite Galois cover over the complement
of the discriminant in a small ball about b are the cosets
of the local monodromy subgroup; their normal finite
extensions give precisely the local points of the fiber.
A normal local analytic germ is irreducible, and its
complement of a proper analytic subset is connected,
giving the converse identification.

A nonzero translation acts without a fixed point in the
affine torsor. Thus if some y has G_y∩A nontrivial, then
b∈T_q. In particular

    T_q empty => A acts freely on Y
              => Y -> Y_0 is finite etale of degree |A|.

The last implication uses the usual finite-group free-action
quotient theorem in characteristic zero; the result is
etale even if the normal base is singular. The converse
need not hold: an affine subgroup that projects injectively
to Sp(V) can carry a nontrivial 1-cocycle and have no fixed
point. The earlier commuting-three-transvection example
exhibits this distinction.

This gives a sufficient W03 target involving only the
ramification of the actual finite map Y->Y_0. Finding a
single point where that map is not etale forces detection.

## 3. Parallel-lift intersection really forces a local translation

Fix a nontrivial symplectic transvection t_v, where v!=0.
Identify A with V. The affine lifts of t_v having a fixed
point are exactly

    g_b=(b v,t_v),      b∈F_q

after absorbing the nonzero transvection coefficient into b.
Indeed the affine fixed-point equation is
(I-t_v)x=b v, and im(I-t_v)=F_q v.
These q lifts are conjugate under A, since conjugation by
translation a shifts b v by (I-t_v)a.

Let R be any irreducible linear ramification divisor in
Y_0 fixed pointwise by t_v (such components occur over
ordinary meridians with nonzero vanishing boundary).
Every y over R has some affine lift of t_v in G_y,
because its image in Y_0 is fixed by t_v. If T_q is empty,
that lift has a fixed point in the affine torsor, hence
is one of the g_b. It is unique because G_y∩A=0.
Consequently the full inverse image of R decomposes into
exactly q pairwise disjoint nonempty closed pieces:

    Y×_(Y_0) R = union_b (Fix(g_b) ∩ preimage(R)).

They are nonempty and permuted transitively by A, since
conjugation realizes every b-shift. Each is closed as a
fixed-point locus intersected with a closed inverse image.
They are disjoint because if y is fixed by two distinct lifts,
then it is fixed by their product g_b g_(b')^(-1), the
nonzero translation (b-b')v.

Conversely the existence of a single intersection of
the indicated parallel-lift pieces, on the actual normal
projective Y, is a sufficient geometric localizer:
its image b in B_m is in T_q. This is exactly the
simultaneous geometry missing from global independently
transported meridians.

## 4. A numerical intersection criterion that would force such a collision

Suppose R as above is an effective Cartier divisor on
Y_0, and there exists an ample Cartier class H_0 on Y_0
such that (N=dim B_m>=2)

    integral_(Y_0) [R]^2 H_0^(N-2) > 0.                 (*)

Then T_q is nonempty.

Proof by contradiction. If T_q is empty, by section 2
the map f:Y->Y_0 is finite etale and the pullback of R
is the q disjoint pieces from section 3. With the
multiplicities inherited from f^*R, each piece is an
effective Cartier divisor F_b on Y: around its support
the total Cartier divisor has just that support, and
outside it extend the local defining equation as a unit.
Translations permute these divisors, preserving f^*H_0.
Distinct F_b have zero intersection because their
supports are disjoint. Therefore

    q integral_Y F_b^2 f^*H_0^(N-2)
      = integral_Y (f^*R)^2 f^*H_0^(N-2)
      = |A| integral_(Y_0) R^2 H_0^(N-2) > 0.

If Y is singular, take a smooth projective resolution
and pull back all Cartier divisors. Their supports
remain pairwise disjoint, and the displayed numbers
are unchanged by the birational projection formula.
The pullback of f^*H_0 is nef and big; perturb it by
a sufficiently small positive multiple of an ample
class on the resolution to obtain an ample rational
polarization. The finitely many positive
self-intersections remain positive by continuity,
and off-diagonal intersections remain zero because
of disjoint supports. On smooth projective Y',
Hodge index / Hodge-Riemann in degree two says the
intersection form on real divisor classes has at
most one positive direction for this polarization.
The q>=2 pairwise orthogonal positive classes violate
that signature. Contradiction.

The stronger condition that R is ample is thus enough,
but positivity of its polarized self-intersection
already suffices. The criterion actually constructs a
point of T_q by contradiction in the projective finite
cover and invokes the established same-X local return.

Important applicability guard: (*) is NOT established
for the linear ramification cover on arbitrary X, and
conditional results above must not be promoted to the
universal existence theorem. Indeed for X with a
non-Hodge primitive rational class annihilating every
divisor (the actual holomorphic top-form construction
of universal-affine-thimble-control.md §8A), the same
global affine group theorem applies. For a fixed degree,
all mod-q restrictions vanish for all sufficiently
large good primes. Hence T_q is empty, and every
Cartier transvection ramification component must
have NONPOSITIVE polarized self-intersection.
Since Y_0 depends on X,m,q but not on that choice of
target, unconditional positivity of these components
would contradict this explicit geometric example.
A viable continuation needs a target-Hodge-specific
intersection or section on Y, not a universal
positivity assertion on the purely linear cover.

## 5. A local group test where translation ramification is exact

Let K be any stabilizer G_y with projection L to Sp(V).
Suppose L contains the central element -I (q odd).
If K∩A=0, the projection identifies K with L, so the
unique lift of -I in K centralizes K. The affine
transformation (a,-I) has a unique fixed point a/2.
Every element of K preserves that point by centrality.
Thus in this local regime fixed-point failure is
equivalent to nontrivial translation ramification.
Without -I or another suitable central element this
equivalence is false, as in section 2.

The aim is still to force a marked Hodge-local
obstruction. These geometric tests identify genuine
collisions and their exact finite-cover implications;
none asserts that the required collision occurs on
every arbitrary original X.

## 6. Exact varying-degree modular lift, if geometric complexity is controlled

The previous fixed-degree finite-prime argument is sufficient but
not necessary. The following elementary quantitative version permits
varying divisor degrees, provided one has actual cochain complexity.
It does NOT turn a merely globally transported packet into a local one.

For a proper complex algebraic divisor D, take a finite simplicial
triangulation of its reduced support and let t be the number of
n-simplices, n=2p. Its integral cochain matrix for

    δ^(n-1): C^(n-1)(D,Z) -> C^n(D,Z)

has at most n+1 nonzero entries per row, each ±1. Let r be its
rational matrix rank. Smith normal form shows that the torsion
order of coker δ^(n-1) is the gcd of its nonzero maximal minors
(take value 1 for r=0). Every r×r minor has row Euclidean norms
<=sqrt(n+1), so Hadamard gives its absolute value
<= (n+1)^(r/2) <= (n+1)^(t/2).

The torsion of H^n(D,Z) is exactly the torsion of this cokernel:
H^n injects into the cokernel, and the remaining image in the
next cochain group is free (a subgroup of a free abelian group).
It follows in particular that every torsion prime is

    <= (n+1)^(t/2).

Thus if q is a prime exceeding this bound, rationally zero
restrictions of integral original classes reduce to zero
modulo q. Indeed a torsion element of order prime to q is
q-divisible inside H^n(D,Z), hence has zero coefficient
reduction. Consequently any actually local nonzero mod-q
restriction with this q bound implies rational detection.

For a finite original integral marked lattice, reduction cannot
increase the rank at such q: its image in the free quotient of
H^n(D,Z) is a rational-rank-r integral matrix, all larger minors
zero identically over Z, and torsion reduces to zero. Full mod-q
rank therefore implies full rational rank, whether or not some
nonzero rational minors vanish modulo q.

In particular a sequence of actual divisors D_q of possibly
varying degrees, with verified triangulation counts t_q and

    log q > (t_q/2) log(n+1),

gives genuine rational detection as soon as one of their
mod-q local fixed-point obstructions occurs. One can use any
sharper Smith-minor or actual integral cohomology torsion
bound instead. This is a finite certificate on the actual
divisor, not a claimed uniform polynomial relation between
its degree and the topology. The earlier fixed-degree
stratification argument supplies a finite bound non-effectively
without explicit triangulations.

No Hodge hypothesis is needed for this coefficient-lifting
step; the target Hodge type is used in the subsequent resolved
support return. The missing existence of a genuinely local
point of T_q persists.

## 7. Arithmetic receipt

Wolfram enumerated all vectors of F_q^4 for q=3,5,7 and all
parallel affine lifts g_b of a transvection. The fixed-point
sets had sizes q^3 each, pairwise intersections empty, and
union size q^4. Every product of two different parallel lifts
had nonzero translation part. Exact outputs:
    q=3:  (27,27,27), max pairwise overlap 0, union 81
    q=5:  (125,125,125,125,125), overlap 0, union 625
    q=7:  seven sets of 343, overlap 0, union 2401
The independently derived group formulas guarantee the same
counts for any symplectic dimension. The enumeration is a
finite algebra test, not evidence that corresponding fixed
DIVISORS intersect on a geometric cover.

Also Wolfram checked the closed-detector descent arithmetic
for X=P^p×P^p, p=2..8 and m=10,25,100,400. For a single
center, s=m^p and N_k=binomial(k+p,p)^2-1. The least k
with N_k>=s exists in all listed examples. At m=100, these
k values for p=2..8 were 13,17,20,24,27,30,34. This only
checks the intersection-dimension bound, not an existence
claim on arbitrary X.

## 8. Direct attempt at a lower-dimensional target through the universal singular incidence

This tests the W03/H09 source construction before assuming any
simultaneous nodes. Let X be a smooth projective 2p-fold and take
L=mH sufficiently jet-generated. The first-jet evaluation is a
surjection of algebraic bundles

    H^0(X,L)⊗O_X -> J^1 L.

Write K for its kernel, of rank r=h^0(X,L)-(2p+1)>0.
The universal singular-point incidence is the smooth projective
bundle I=P_X(K) of lines in K_x: its point (x,[s]) has the
actual section s singular at x. The parameter map
b:I->B_m is given by the base-free tautological line bundle
ξ=c_1(O_I(1)); dim I=2p+r-1=N_m-1.

Take α a rational primitive Hodge residual annihilating ALL
actual codimension-p algebraic classes, and assume only
lower-codimension Hodge algebraicity on smooth projective X.
Then α c_i(K)=0 for every i>=1. For i>p this follows by degree;
otherwise, pair α c_i(K) against every class of complementary
degree 2(p-i). Only Hodge type (p-i,p-i) pairs nontrivially,
and perfect rational Hodge duality reduces the test to rational
Hodge classes of this degree. They are algebraic by the lower
codimension input, so their product with c_i(K) is an algebraic
class of codimension p, annihilated by α. This proves zero
by Hodge duality and semisimplicity.

Let π:I->X. The projective bundle relation in ξ (with the
line convention, signs immaterial here) therefore gives

    ξ^r π^*α=0.

The lower products ξ^j π^*α for 0<=j<r are nonzero, by the
projective bundle cohomology basis and α!=0.

Now cut I by r general hyperplanes in the PARAMETER space
B_m. Their pullbacks belong to the actual base-free subsystem
of ξ; repeated Bertini gives a smooth complete intersection Y
of dimension 2p-1 (or an empty final intersection).
The previous free-divisor kernel theorem, applied successively
on the smooth cuts, implies

    α'|Y=0 iff ξ^r α'=0,      α'=π^*α.

To see the iteration, start with ξ^(r-1)α' restricted to the
first smooth cut: its vanishing is equivalent to ξ^r α'=0.
Then apply the same identity on that cut to ξ^(r-2)α',
and continue. Each cut uses the restricted base-free
subsystem and can be chosen transverse. In particular
the pullback of the marked α through this generic
singular-incidence Y->X is zero. Stopping before r cuts
retains α but leaves the incidence dimension >=2p,
not the required smaller dimension for codimension induction.

Thus the natural attempt to take a general lower-dimensional
linear section of the universal singular-point incidence
does not produce a source for a genuinely unknown residual.
The first-jet incidence geometry is an actual projective bundle,
but its characteristic cohomology is inherited from X; its
generic lower-dimensional cuts do not escape that channel.
The route remains open for singular/specially constrained
multiple-point incidence with genuinely new primitive period.

## 9. Self-review against the original workpack

* W02/W03: the closedness result for T_q uses openness of the
  restricted etale morphism, not properness of its image; section 3
  uses actual fixed loci on a common normal Galois cover, not
  independent conjugating paths.
* Parallel-lift collision is sufficient, not necessary. Even local
  fixed-point failure without translations remains possible. The
  zero-vanishing-boundary case is not silently excluded from ordinary
  cohomological detection.
* The positivity test uses a genuine Cartier R and a genuine ample
  class; it is not known for the required covers and is obstructed
  in the target-independent form by the non-Hodge example.
* The cochain prime bound uses integer torsion and actual mod-q
  coefficient reduction; rational Hodge theory is not asserted
  over F_q.
* First-jet incidence: the vanishing of α c_i(K) explicitly uses
  lower-codimension Hodge induction and the full algebraic
  annihilator assumption. It does not apply to an arbitrary
  primitive α that already has some algebraic detector.
* The local source existence obligation of W02/W03 remains exactly
  nonempty Z_m(α) (or nonempty T_q at a verified lifting prime) for
  every nonzero rational primitive α. No substitute target or new
  GST axiom is introduced. The atlas is unchanged.
* Both arithmetic fixtures and the independent Python check
  gst-localization-check.py completed. No new Lean compilation is
  claimed because these are geometric research proofs; the current
  changes do not touch the prior kernel-checked Lean spine.
