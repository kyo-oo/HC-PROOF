# Connected ample discriminants and primitive signed-copy GST return

Base: e511d1a40cc259790519d17036afad259f9a9ddf.
Target: the unchanged `GSTHodgeProofSpine.GSTHypothesis` on canonical data.
All Chow and cohomology groups have rational coefficients. This is a
classical–GST mathematical derivation, not a newly compiled Lean theorem.

The previous conic construction used possibly disconnected discriminants
and a separate product to recover primitive middle degree. Here every
original primitive source problem is transferred into the anti-invariant
primitive middle degree of a smooth rational conic with ONE smooth
connected ample discriminant. The transfer works on an entire nonempty
open of arbitrarily positive linear systems, not just one chosen fiber.
A signed-copy mechanism cancels the ambient Gysin term, while an explicit
normal-bundle normalization cancels the remaining primitive error.

## 1. Normalize the normal line without changing the source variety

Let Z be a smooth connected projective divisor in a smooth projective
rational variety C. Write h=c1(H|Z) for an ample H on C, and d=c1(N_Z/C).
Choose positive integers a,b sufficiently large that the systems on Z
with line bundles N_Z/C^(-1) tensor H|Z^a and N_Z/C^2 tensor H|Z^b
are very ample. Choose smooth divisors S1,S2 from them, transverse to
each other (when dim Z=1, choose disjoint zero-dimensional divisors).
Thus their classes are

    s1 = -d + a h,     s2 = 2d + b h.

Blow up C along S1, then blow up along the copy of S2 in the strict
transform of Z. Both centers are smooth codimension two. The strict
transform of Z at each step is isomorphic to Z, because the restricted
blowup is along a Cartier divisor. Let C' be the result, r:C'->C the
composite, F1 the total pullback of the first exceptional divisor, and
F2 the second exceptional divisor. On Z,

    F1|Z = s1, F2|Z = s2,
    c1(N_Z/C') = d-s1-s2 = -(a+b)h.                  (1)

This identity holds for the line bundles, not just their classes.

The divisor -2F1-F2 is r-ample. Indeed over S1\S2 the reduced fiber
is a P^1 of degree 2 for this divisor, and over S2\S1 it is a P^1
of degree 1. Over the intersection the reduced fiber is two P^1's:
the strict transform of the first fiber and the new exceptional
fiber. In local coordinates Z=(x=0), S1=(x=y=0), S2=(x=z=0),
the first blowup chart meeting the strict Z has x=yt, Z=(t=0),
and the second center is (t=z=0). It meets the old exceptional
fiber at one simple point. Therefore the degrees of (F1,F2) on
these two curves are (-1,1) and (0,-1), respectively, giving degree
1 on each for -2F1-F2. The reduced fibers have no higher-dimensional
components; positivity on each curve gives ampleness on every fiber,
and the relative ampleness criterion applies. Consequently for K large

    H' = r^*H^K tensor O(-2 F1-F2)

is ample on C', with

    c1(H'|Z) = (K-2a-b) h = kappa h,   kappa>0.     (2)

The normalized normal line is a NEGATIVE power of the SAME original
polarization, while the new ample restriction is a positive power.
No assumption on the Chow ring of Z or C is used. C' is still rational.
For dim Z=0 the source algebraicity is automatic and no transfer is
required.

## 2. Signed-copy primitive transfer in a codimension-three blowup

Suppose now dim Z=2q, and alpha is an arbitrary rational primitive
middle (q,q) Hodge class on Z, so h alpha=0. Take

    Cbar = C' x P^2,
    Z0 = Z x {z0}, Z1 = Z x {z1}, z0 != z1,
    b:B = Bl_(Z0 disjoint union Z1) Cbar -> Cbar.

Cbar and B are smooth rational of dimension 2q+3. Write i_i:Z_i->Cbar,
j_i:E_i->B, e_i:E_i->Z for the embeddings and exceptional projections,
and xi_i=c1(O_Ei(1)), using the projective bundle of lines convention.
The rank-three normal bundles of BOTH centers are

    N_i = H|Z^(-(a+b)) + O_Z + O_Z.

In particular c1(N_i)=-(a+b)h and c2(N_i)=c3(N_i)=0. Let Hbar be the
external product of H' and O_P2(1), and for t sufficiently large put

    M = b^* Hbar^t tensor O_B(-E0-E1),  ell=c1(M).

M is ample; on E_i its class is t kappa e_i^*h+xi_i. Define

    B_i(alpha) = j_i* e_i^* alpha,
    beta(alpha) = B_0(alpha) - B_1(alpha) in H^(2q+2)(B).       (3)

These are actual algebraic correspondence actions in both theories.
By the projection formula and h alpha=0,

    ell B_i(alpha) = j_i*(xi_i e_i^*alpha),
    ell^2 B_i(alpha) = j_i*(xi_i^2 e_i^*alpha).

For the codimension-three smooth blowup, the excess-intersection formula
is

    b^* i_i* alpha
      = j_i*(c2(e_i^*N_i/O_Ei(-1)) e_i^*alpha)
      = j_i*((xi_i^2 + e_i^*c1(N_i) xi_i
                        + e_i^*c2(N_i)) e_i^*alpha).

The additional terms vanish by (1) and h alpha=0. Also i_0*alpha=i_1*alpha
in cohomology: both are the pushforward along Z->C' tensored with the
point class in H^4(P^2). The cancellation needs neither of these
pushforwards to be zero or known algebraic. Therefore

    ell^2 beta(alpha) = 0.                                   (4)

This is precisely the primitive condition in degree 2q+2 on B of odd
complex dimension 2q+3. The key is the SIGNED difference of the two
copies of the SAME alpha, not the existence of an algebraic alpha.

## 3. A single smooth connected ample branch and exact return

Choose any sufficiently divisible/large integer r>0 with M^(2r)
very ample, and a section s with divisor D smooth and both F_i=D∩E_i
smooth of expected codimension. This is a nonempty Zariski open by
Bertini for B and the two smooth E_i; D is connected by weak Lefschetz.
Put i:D->B, u_i:F_i->D, g_i:F_i->Z. The family can vary over the
entire open, with fixed B,Z,E_i,M. Write xi_i also for its restriction
to F_i and set

    delta_s(alpha) = i^* beta(alpha) in H^(2q+2)(D).

Now dim D=2q+2, and by weak Lefschetz the middle restriction is injective.
Moreover the Gysin map i_*:H^(2q+4)(D)->H^(2q+6)(B) is injective:
its Poincare dual is the weak Lefschetz isomorphism in degree 2q.
Using i_* i^* y=2r ell y and (4),

    i_*(ell|D delta_s(alpha)) = 2r ell^2 beta(alpha)=0,
    ell|D delta_s(alpha)=0.                                  (5)

Thus delta_s(alpha) is primitive middle on D for EVERY member of the
chosen open, not just for a special polarization or limiting branch.

The return uses F0, a relative degree-2r hypersurface of the P^2 bundle
E0 over Z. As a divisor on E0,

    [F0] = 2r(xi_0+t kappa e_0^*h).

Base change at the transverse divisor intersection gives

    i^*B_0(alpha)=u_0* g_0^*alpha.

The normal line of F0 in D is O_B(E0)|F0, of class -xi_0. Therefore

    g_0* u_0^* u_0* g_0^*alpha = -g_0*(xi_0) alpha = -2r alpha,
    g_0* u_0^* i^*B_1(alpha) = 0.

Here g_0*xi_0=e_0*(xi_0 [F0])=2r, since e_0*xi_0^2=1 and
 e_0*xi_0=0. No smoothness of individual g_0 fibers is required;
F0 and Z are smooth and the proper Gysin map is defined. We obtain

    T_s = -(1/(2r)) g_0* u_0^*,
    T_s delta_s(alpha)=alpha.                                (6)

The inverse is an actual combination of algebraic correspondences,
with the same cycle-class compatibility in rational Chow. Consequently
alpha is algebraic iff delta_s(alpha) is algebraic. The forward direction
uses (3); the reverse direction uses (6), not an abstract Hodge inverse.

## 4. The actual conic and the universal reduction

Apply the existing split-conic construction with L=M^r and section s:

    f:Y_s -> B,    u v = s w^2,
    tau:[u:v:w] -> [v:u:w].

Y_s is smooth rational projective, dimension 2q+4. The discriminant
is exactly D, connected, smooth and ample. If A_D=(j_*g^* - j'_*g'^*)/2
and R_D=-g_*j^* are the two ruling maps of the previous note, set

    Gamma_s(alpha) = A_D(delta_s(alpha)),
    U_s = T_s R_D.

Then U_s Gamma_s=1. The class Gamma_s is anti-invariant under tau.
For the ample conic polarization c1(O_Y(1))+f^*((r+v)ell) with v large,
its product with Gamma_s equals A_D(v ell|D delta_s)=0 by (5) and the
previous ruling multiplication identity. Hence Gamma_s is a rational
primitive anti-invariant middle Hodge class of codimension q+2 on Y_s.
It is algebraic iff alpha is algebraic. The transfer and return exist
on the whole smooth open (use its nonzero affine section cone for the
conic equation); cohomologically they are maps of local systems. In particular the transferred class is Hodge on every fiber.

This restricted family is UNIVERSAL for the original source problem.
Indeed let X be any smooth connected projective variety of dimension n.
A general linear projection from an embedding gives a birational map
onto an integral hypersurface in P^(n+1). Embedded resolution gives a
smooth strict transform Z in a smooth projective rational ambient C.
If necessary resolve the rational map Z -> X by principalizing its
base ideal on Z: each smooth center in Z can also be blown up in C,
so the new strict transform is still a smooth divisor of a rational C.
We obtain a proper birational morphism Z -> X, whose pullback has
proper pushforward left inverse in cohomology and Chow.

For any rational Hodge class on Z use the Lefschetz decomposition for
the restriction h of a C-ample class. Each primitive summand a has
codimension u with 2u<=n. Put m=n-2u. The variety Z x P^m is still a
smooth divisor in the rational ambient C x P^m. With v the hyperplane
of P^m the class

    a' = sum_(j=0)^m (-1)^j h^j a tensor v^(m-j)

has primitive middle degree for h+v: the two multiplication terms
cancel telescopically, and the endpoint terms vanish by v^(m+1)=0
and h^(m+1)a=0. Integration over P^m returns exactly a. This is the
previous primitive-padding law, now INSIDE the class of smooth
divisors of rational ambients. Apply sections 1-3 to Z x P^m and a'.
If every resulting Gamma_s(a') has an algebraic representative, then
successive algebraic returns give a, then every Hodge class on Z,
then every Hodge class on X.

Thus universal Hodge algebraicity is equivalent to algebraicity of
primitive anti-invariant middle Hodge classes on these connected-ample
split conics. The restricted statement can even quantify only over
very-general s in each full linear system: the return is valid for
EVERY s in its smooth open, so any one successful such s suffices for
the transferred class. By the branch strict converse, universal Hodge
algebraicity gives the original GSTHypothesis, with the original
realized finite letters and Krylov seed. No replacement definition or
conditional seed has been inserted.

## 5. Arbitrarily many actual source-copy channels and one cyclic graph

The two-center construction extends to k>=2 distinct points z_i in P^2.
Choose them to be a k-element orbit of the automorphism
[x:y:z]->[zeta x:y:z], zeta a primitive kth root of unity, e.g. the
orbit of [1:1:0]. Blow up the k disjoint copies of Z. Everything
above holds with E0+...+E_(k-1) in M. The automorphism lifts to B and
M carries the induced linearization. Choose 2r divisible by k and
large enough for an invariant linear system to be basepoint-free:
for any point choose a section of M^(2r/k) nonzero on its finite
orbit, then take the product of all its translates. Its norm is an
invariant section nonzero at that point. Bertini for this linear
system gives smooth connected ample D and smooth F_i. The symmetry
lifts to Y_s (acting on its L-valued coordinates by the induced
linearization) and commutes with tau.

For any tuple (a_i) of primitive middle Hodge classes on Z with
sum a_i=0, the formula beta=sum B_i(a_i) is primitive by exactly (4).
The transfers Gamma_s on every slot, together with T_i R_D, give
an injection of the coefficient space

    { (a_0,...,a_(k-1)) : sum a_i=0 }

into the anti-primitive middle on Y_s. Every coordinate has an
explicit algebraic return. This uses all actual centers/fibers, not
merely a synthetic permutation matrix. If all coordinates are
algebraic on Z, the transferred sum is algebraic on Y. Conversely
an algebraic transferred sum gives an algebraic source for EVERY
coordinate on Z.

For fixed a!=0 the orbit of Gamma_s(a,-a,0,...,0) under the cyclic
shift spans exactly k-1 dimensions. Indeed the k adjacent differences
span the augmentation ideal of Q^k and have the sole relation that
their sum is zero; exact coordinate extraction transports this rank
back. When a is algebraic this is an actual native seed and actual
realized automorphism graph, a rank-(k-1) cyclic GST block. More
generally the shift operates on the copy index and acts as the identity
on the Hodge coefficient a. It does not supply a source on Z or turn
a nonalgebraic coordinate into an algebraic one. On the whole injected
space the algebraic-source defect is the augmentation ideal tensored
with the Hodge-source defect of the primitive coefficient space
(where algebraicity means membership in actual cycle-class image).
This gives a genuine geometric source amplification mechanism, with
an exact extraction that exposes what it cannot create.

## 6. Exact primitive Gram transport and realized source blocks

For primitive middle classes a,b on Z, the exceptional self-intersection
and disjointness compute, without any unknown Hodge projector,

    integral_B ell B_i(a) B_j(b) = -delta_(i,j) integral_Z a b.

Indeed on E_i the integrand in its own term has fiber factor
-(t kappa h+xi_i)xi_i, whose fiber integral is -1 on each P^2.
Multiplication by [D]=2r ell gives the pairing on D. Apply the
previous conic signed-ruling Gram identity, with its second minus
sign. For sum-zero tuples a=(a_i), b=(b_i) this gives

    integral_Y Gamma_s(a) Gamma_s(b) = 2r sum_i integral_Z a_i b_i.  (7)

Both sides have the SAME Hodge-Riemann sign, since the middle
codimensions differ by two. The primitive positive Gram form has
therefore been transported exactly, up to the positive scalar 2r.
The return is not merely a Betti-rank assertion. For any algebraic
candidate c in middle degree on Y, let c^-=(c-tau^*c)/2. The same
pairing computation with an arbitrary c gives

    integral_Y Gamma_s(a) c
      = -sum_i integral_Z a_i (g_i* u_i^* R_D(cl(c^-))).          (8)

Each expression in parentheses is the cycle class of an actual
rational Chow cycle on Z. Thus a detecting cycle for a transferred
primitive class can be returned to an actual detecting cycle for
at least one original coordinate; a nonzero number cannot be
obtained from a formal nonrealized fold.

Let W be any rational subspace of primitive middle Hodge classes on
Z with a basis of actual algebraic cycle classes (it need not be
the whole primitive Hodge space). Equations (6)-(7) construct an
actual algebraic basis of the augmentation tensor W on Y, with
nondegenerate intersection Gram matrix. Invert this rational matrix
and form the corresponding algebraic dual probes. By section 3 of
`universal-strict-converse.md`, each rank-one operator

    x -> (integral_Y x dual_i) basis_j

is a rational word of individually realized finite closed letters,
acting compatibly on actual native cycles. Their finite sum for
successive basis indices is one strict word whose native first basis
seed has orbit spanning the entire augmentation tensor W. Outside
this block no coverage is claimed. This uses the branch's genuine
source-to-word compiler, not an arbitrary endomorphism matrix as a
replacement for a realized word. The rank is (k-1) dim(W), and no
new source assumptions outside W are used.

## 7. Full linear system monodromy and the generic actual source theorem

This subsection concerns the FULL system |M^(2r)|, not just its
cyclically symmetric subsystem. Let B be any fixed smooth connected
projective base, ell ample, and r sufficiently large. Let d=dim D.
For odd d the even cohomology of D is inherited from B below middle
by weak Lefschetz and above middle by hard Lefschetz on D. For even
d=2p, the middle cohomology has the orthogonal decomposition

    H^d(D) = i^*H^d(B) direct-sum V_s,
    V_s = ker(i_*:H^d(D)->H^(d+2)(B)).

Indeed the pairing on the first summand is the pairing on B against
2r ell and is nondegenerate by hard Lefschetz on odd-dimensional B.
The orthogonal splitting is rational and Hodge-compatible.

For sufficiently large r the standard Picard-Lefschetz theorem for
this complete linear system makes the vanishing local system V_s
irreducible (if nonzero). To recall the relevant hypotheses: the
singular-point incidence is a projective bundle over B, using first
jet generation, so its image discriminant is irreducible. High
powers give second-jet generation at a point and basepoint freeness
away from an imposed double point, so a general singular member
has just one ordinary node. A general pencil meets the nodal locus
transversely. Its vanishing cycles span V_s by the Lefschetz pencil
theorem, and the meridians of the irreducible nodal discriminant
conjugate these vanishing lines under monodromy. If a nonzero invariant
subspace W of V_s contains w!=0, choose a vanishing cycle delta with
(w,delta)!=0 using nondegeneracy and spanning. Subtracting w from its
Picard-Lefschetz transform puts a nonzero multiple of delta in W.
All its conjugate lines then belong to W and span V_s. This proves
the needed irreducibility over Q, not an inference from rank alone.

For d>=2 even, V_s has Hodge type other than (p,p) for large r. In
fact by adjunction and the restriction exact sequence
0->K_B->K_B(D)->K_D->0, h^0(K_D) grows without bound for large r,
whereas h^(d,0)(B) is fixed. The complement therefore has a nonzero
(d,0) part. Here growth follows from Serre vanishing and the leading
ample Hilbert polynomial of K_B(D). For d=0 the Hodge algebraicity statement is automatic and this
non-Tate-type argument is not needed.

On a simply connected cover of the smooth parameter open, each
nonzero rational flat vector of V defines a closed analytic Hodge
locus (membership in F^p). This locus cannot be the entire cover:
otherwise all its monodromy conjugates would be Hodge at a fixed
fiber, and their rational span would be V, contradicting the
non-(p,p) type just proved. There are countably many rational flat
vectors. Equivalently by the Hodge locus algebraicity theorem their
loci downstairs are a countable union of proper algebraic loci.
Thus for very-general smooth s there are NO nonzero rational Hodge
classes in V_s. The full middle Hodge space is inherited from B.

**Actual source theorem in this family.** If B has algebraic rational
Hodge classes in every degree, every very-general D in these systems
also has algebraic rational Hodge classes: below and at middle use
restriction of actual Chow cycles on B and above middle multiply
actual cycles by the required power of ell|D. The conic Y_s has the
same property by the exact blowup/projective-bundle decomposition
of its invariant and anti-invariant parts. By the branch's strict
converse, the original native single-fold orbit law holds on EVERY
such Y_s (all codimensions), for the canonical data. This is a genuine
source result for whole varying families, not just the linear rank
of a fixed class. In particular B=P^N for any N and D very general of
sufficiently high even degree gives an unconditional family. If B
has algebraic Hodge classes and D is arbitrary smooth, the only
possible additional Hodge-source defect comes from its middle
vanishing sector (or its corresponding anti-middle on the conic).

For the universal signed-copy family in sections 1-4, the transferred
primitive classes lie precisely in the inherited summand, and their
algebraicity on a very-general D is equivalent to algebraicity on Z
by (6). Therefore Picard-Lefschetz removal of the vanishing rational
Hodge classes CANNOT supply those inherited sources merely by passing
to very general s. In particular one must not apply the above source
theorem under the unsupported assertion that B has algebraic Hodge
classes just because B is rational. It includes blowups along the
unknown Z. Its exact Chow return would make such an assertion
already imply the desired Hodge-source conclusion.

## 8. Exact arithmetic receipt and scope

The companion Python script checks the normal-line normalization,
relative ampleness degrees on both exceptional curves, self-intersection
return, telescoping and the cyclic augmentation ranks. Wolfram returned
normal -(a+b)h, ample restriction (K-2a-b)h, return scalar 1, and all
augmentation ranks k-1 for k=2..20. These arithmetic tests are
independent of the classical geometric proof and do not prove the
universal algebraicity of the inherited signed-copy space.

The exact source target is now algebraicity of the transferred
anti-primitive class Gamma_s(alpha) in the restricted connected-ample
family. The construction proves both directions of the transfer, the
primitive condition, the varying-fiber consistency, and the actual
cyclic orbit when the coefficient has a source. It does not produce
an algebraic representative of an arbitrary original alpha. Neither
`GSTHypothesis` nor the canonical Hodge family has been modified.
