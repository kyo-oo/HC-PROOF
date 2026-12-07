# GST geometric join and full source closure on very general split binary hypersurfaces

Base: bbdafc85c4e5b9d04a03a9e832f08e8d37899178.
This extends the actual component-grid construction to a complete Hodge
source construction on a class of original varieties, not a replacement
for the universal GST target. It combines the owner's native Gram,
component-span and strict fold with classical monodromy and blowup geometry.
The proof is mathematical, not a Lean verification of the geometry.

## 1. Exact primitive geometric join law

Let A={F_A=0} in P^(2a+1) and B={F_B=0} in P^(2b+1) be smooth
hypersurfaces of the same degree d>=2, where a,b>=0. In dimension
zero smooth means d distinct points; primitive H^0 means the
kernel of summation over those points. Put

    X={F_A(x)+F_B(y)=0} in P^(2a+2b+3),
    p=a+b+1.

The blocks are disjoint. Euler's identity and smoothness of A,B
show smoothness of X. The copies A (y=0) and B (x=0) inside X
are disjoint smooth centers. Blow them up, pi:M->X, with
exceptional divisors E_A,E_B. Let J be the strict transform of
{F_A=F_B=0} inside X. Then J is the smooth P^1 bundle

    q:J=P_{A x B}(O_A(-1) ⊕ O_B(-1))->A x B

(using the lines convention). Its map to X is the actual join
map, including the two vertex sections. To check this description
near A, choose an affine chart meeting A. The smooth equation
locally eliminates the transverse F_A coordinate, leaving the
2b+2 coordinates y as a regular normal system to A. The divisor
F_B(y)=0 has multiplicity d in this ideal. In a blowup chart,
write y=t y' and divide F_B by t^d; the transformed equation
F_B(y')=0 makes the exceptional direction a point of B.
The chart near B is symmetric. Away from the vertices the map
is an isomorphism; the charts glue with the displayed projective
bundle. In particular both blowup multiplicities are exactly d.

Write h_A,h_B for the pulled hyperplane classes and xi for the
first Chern class of the dual tautological line on J. Then

    pi^*h|J=xi,
    E_A|J=xi-h_B, E_B|J=xi-h_A,
    c_1(N_(J/M))=d(h_A+h_B-xi).                    (1)

Indeed the two vertex sections are zero loci of the projections
of the tautological line onto the other summand. The strict
transform divisor class is d pi^*h-d E_A-d E_B. Its restriction
has degree -d on a fiber of q.

For u in primitive H^(2a)(A,Q), v in primitive H^(2b)(B,Q),
put beta=q^*(u tensor v) and define the actual correspondence

    K(u⊗v)=pi_* i_* beta in H^(2p)(X,Q),   i:J->M.

This is rational and increases Hodge bidegree by (1,1).
The exceptional restrictions of i_*beta vanish. In fact J
meets E_A and E_B transversally in the sections A x B. Over A
its normal projective bundle is canonically A x P^(2b+1)
(the normal bundle of A in X is O_A(1)^(2b+2)). Restriction
of i_*beta is therefore the push of u tensor v under
A x B -> A x P^(2b+1). The push of primitive v to projective
space is zero by projection formula and primitivity. This also
works for b=0 because v has total sum zero. Symmetrically for E_B.

Use the blowup cohomology formula. The restriction of any
class gamma=pi^*w+sum i_E*(xi_E^(j-1)rho^*c_j) on an
exceptional divisor is rho^*(w|center)-sum xi_E^j rho^*c_j,
where 1<=j<=codim(center)-1. The projective bundle formula
makes these powers independent, including j=0. Because
i_*beta restricts to zero on both exceptional divisors,
all its exceptional coefficients vanish, and w is its
blowdown. This proves

    i_*beta = pi^* K(u⊗v).                          (2)

No separate hypothesis on K|A or K|B is needed.

K is primitive: by weak Lefschetz and duality the sole
nonmiddle degree-2p+2 direction is ambient, so it suffices
to integrate K h^p on X. This equals integration
of beta xi^p on J; q_*xi^p is a polynomial in h_A,h_B of
homogeneous degree p-1=a+b. Each monomial paired with u,v
vanishes unless its exponents are a,b by dimension, and that
term vanishes by primitive orthogonality (also for a or b=0).
Thus pairing with h^p is zero; on the smooth hypersurface
this is equivalent to primitive middle degree.

The exact Gram law follows from (1), (2), self-intersection,
and projection formula, for all primitive u,u',v,v':

  integral_X K(u⊗v) K(u'⊗v')
    = integral_J q^*((u u')⊗(v v')) d(h_A+h_B-xi)
    = -d (integral_A u u') (integral_B v v').         (3)

Terms h_A,h_B cannot contribute because their fiber degree
is zero; q_*xi=1. The tensor pairing is nondegenerate on
primitive cohomology by polarization, so K is injective.
On rational primitive Hodge spaces its sign-corrected pairing
is precisely d times the positive tensor product pairing.
If u,v are actual rational algebraic classes, this map gives
actual algebraic classes on X: pull the two cycles to the
projective bundle, push to M, then push to X. A product of
classes in a number field is allowed by scalar extension and
rational descent. All maps are equivariant under the separate
linear automorphisms of the two blocks preserving their forms.
Iterating joins of k blocks multiplies the unsigned pairing
by (-d)^(k-1), and the positive Hodge pairing by d^(k-1).

## 1.1. Explicit grid frame (no premise from a previous local file)

Write P_j=product_(a=1..d)(y_j-lambda_(j,a)x_j). For each
root tuple a impose the p+1 linear equations

    Z_a: y_j=lambda_(j,a_j)x_j  (all j).

These are actual P^p's contained in X. Their primitive classes
xi_a=[Z_a]-H^p/d are precisely the iterated joins of the
primitive root classes e_(a_j)-1/d sum_b e_b. To see the
ambient subtraction exactly, hold every other index fixed
and sum over one index. The d planes together form the
restriction to X of the p fixed linear equations, with
multiplicity one, hence their sum is H^p. Expanding all
root projections now gives xi_a. The point-class pairing
on one root block is I_d-J_d/d, where J_d has all entries
one. Therefore (3) gives the exact tensor Gram

    Q(xi_a,xi_b)=(-d)^p product_j (delta_(a_j,b_j)-1/d)
                 = -(1-d)^k/d,

where k is the number of matching coordinates. The rank is
(d-1)^(p+1), the product of the primitive root ranks. Any
first d-1 projected root classes form a basis, so their
full tensor box is an explicit primitive basis. This gives
the actual grid frame independently of relative Hilbert
component and pencil arguments.

## 2. Exact monodromy for one binary block

Take the parameter space U of monic degree-d binary forms
P(x,y)=product(y-lambda_i x) with distinct finite roots;
roots unordered. Its fundamental group is the braid group.
Let M_P={P(x,y)=1}. The cyclic deck action on M_P is simultaneous
scaling of (x,y) by a d-th root of unity. Its smooth compactification
is the cyclic plane curve C_P={P(x,y)=z^d}; the d omitted points
(z=0) are fixed by the deck group. Thus in H^1(M_P), the
trivial character has dimension d-1, and every nontrivial
character q has dimension d-2, equal to that of H^1(C_P)_q.
The first statement also follows by the unramified quotient
M_P/mu_d=P^1 minus the d roots, using finite-cover transfer.

Here is a direct calculation of irreducibility of the nontrivial
character monodromy. Use homology and one nontrivial q (changing
to dual cohomology only replaces q by q^(-1)). On the punctured
affine line there are d free oriented loop generators. With
rank-one local coefficients taking each loop to q, the cellular
boundary is (q-1) times the sum of coordinates. Passing to the
punctured sphere adds the relation of their product, whose
chain vector is w=(1,q,...,q^(d-1)). It is in the sum-zero
space because q^d=1. Filling the branch punctures on the cover
adds only deck-invariant local loops, so in the q-sector the
compact curve homology is exactly

    V_q={v in C^d: sum v_i=0}/C w.

For the elementary braid sigma_i the free-loop action is
x_i -> x_i x_(i+1) x_i^(-1), x_(i+1) -> x_i. The chain
rule for paths with local coefficients gives

    sigma_i e_i=(1-q)e_i+q e_(i+1),
    sigma_i e_(i+1)=e_i,
    (sigma_i-I)v=(v_(i+1)-q v_i)(e_i-e_(i+1)).       (4)

All other e_j are fixed. In particular w is fixed. If a
choice of deck lift of the braid changes these matrices by
a scalar root of unity, this finite central twist does not
change irreducibility or finiteness of the possible orbits. If a
nonzero invariant subspace of V_q contains [v]!=0, then some
v_(i+1)-q v_i is nonzero (otherwise v is a multiple of w).
It contains [e_i-e_(i+1)]. For d>=3 these vectors are nonzero
modulo w, and applying the adjacent braid-minus-identity
operators gives adjacent differences with nonzero coefficients
1 or q. Propagate in both directions. The adjacent differences
span the sum-zero space, so the invariant subspace is all V_q.
This establishes irreducibility even in the q=-1 case.

The Hodge numbers of C_P in a nontrivial character indexed by
1<=k<=d-1 are d-k-1 and k-1 (possibly exchanged under the
inverse convention for the deck generator). For example under
z->zeta z, holomorphic residues are numerator monomials of
degree d-3 times the standard projective volume form divided
by P-z^d. The z^j monomial has weight j+1, so counting the
remaining binary monomials gives d-k-1. Complex conjugation
gives the other count. The intersection polarization supplies
an invariant nondegenerate Hermitian form of that signature.
When 2<=k<=d-2 both signs occur. The monodromy is then infinite:
if it were finite, averaging would give a positive definite
invariant Hermitian form, and by irreducibility/Schur any two
invariant nondegenerate Hermitian forms are real scalar
multiples, contradicting the indefinite signature.
Hence for such a character no nonzero vector has finite
monodromy orbit. Indeed the span of a finite orbit would be
an invariant nonzero subspace, thus the entire irreducible
space, on which the action would be a finite permutation
quotient. For d=2 the nontrivial space is zero.

## 3. Very general rational Hodge classes have finite orbit

Now vary independently p+1 binary forms in U^(p+1). The
family X={sum_j P_j=0} is smooth projective. Over a simply
connected coordinate neighborhood the rational cohomology
local system is countable. For each rational flat section
the Hodge condition is a closed complex analytic condition
(on the middle degree it is membership in F^p; rationality
implies also the conjugate condition). Discard all proper
Hodge loci of all sections in a countable covering of the
base. Equivalently use the usual very-general Hodge locus
principle for a polarizable rational VHS. At every remaining
parameter any rational Hodge vector continues locally as a
Hodge vector. Its continuation along paths remains Hodge by
the analytic identity theorem on the connected universal
cover. Its entire monodromy orbit lies in the rational
primitive Hodge space at the original parameter. After a
fixed integral multiple it is in the integral lattice
modulo torsion. Monodromy preserves the polarization, which
is definite on this space. A bounded norm sphere in a
lattice has finitely many points. Therefore the orbit is finite.
This argument needs only the complement of countably many
proper analytic loci; algebraicity of Hodge loci can be used
to interpret 'very general' in its usual algebraic sense.

## 4. Character decomposition and exclusion of varying sectors

Use the classical homogeneous Sebastiani-Thom theorem in
its natural local-system form for a sum of independent
isolated homogeneous singularities. For M={sum_j P_j=1},

    H^(2p+1)(M,C) = tensor_j H^1(M_(P_j),C).

This is the reduced-cohomology suspension product in middle
degree. For two summands the geometric join map on the
global homogeneous Milnor fibers uses (x,y,t) mapped to
((1-t)^(1/d)x,t^(1/d)y), 0<=t<=1, and the usual suspension
isomorphism is induced through this join. This describes
the naturality used here: the formula is continuous over
the parameters and commutes with independent deck scalings. The diagonal mu_d acts as the
product of the block characters. The free degree-d cover
M->P^(2p+1) minus X, followed by the Gysin sequence for
the smooth hypersurface, identifies its diagonal-invariant
part with H^(2p)_prim(X,C) (up to Tate twist). Thus under
G=(mu_d)^(p+1)/diagonal the character vector k=(k_j)
with sum k_j=0 mod d has dimension

    product_j (d-1 if k_j=0 else d-2).              (5)

The base parameter monodromy acts separately on each factor.
The external classical input here is the equivariant
Sebastiani-Thom isomorphism, not an algebraic cycle assertion.
The dimensions also follow from the independent-block
Jacobian ring, as used in Section 5.

Any finite-orbit vector in this tensor has zero component
on a character with some 2<=k_j<=d-2. Indeed the projection
onto this character commutes with monodromy. Fix the other
factors, write the projected vector along a basis of their
tensor product. Finite orbit under the j-th braid group
implies each coefficient in V_(q_j) has finite orbit;
Section 2 forces every coefficient to be zero.

For a rational vector, the projections at Galois-conjugate
characters are conjugate (the projectors are finite sums
of rational geometric operators with cyclotomic scalars).
If one nonzero k is not 1 or d-1 it is already interior.
If k=1 or d-1 and phi(d)>2, a unit modulo d sends it to
an interior k. For d>=3 the only d with phi(d)<=2 are
3,4,6. Consequently for d other than 3,4,6 every rational
primitive Hodge vector at a very general parameter belongs
to the all-zero character sector. This sector has dimension
(d-1)^(p+1). The explicit grid of planes from Section 1.1 is contained in it (each plane is preserved by every
block scaling) and has exactly this rank. Alternatively
join all the zero-dimensional primitive root spaces using
(3), which gives the same rank and actual equations.
So the grid spans ALL primitive rational Hodge classes,
not merely a subspace, for these parameters.

## 5. The exceptional small degrees 3,4,6: actual join closure

The preceding calculation in these degrees rules out all
but k_j in {0,+1,-1}. Which remaining sectors can be Hodge?
The Griffiths residue description states that H^(2p-l,l)_prim
is the degree (l+1)d-2(p+1) part of the Jacobian ring of F.
Under block scaling, the character of a numerator in block
of degree s_j is s_j+2 mod d, due to the volume form.
The Jacobian ring is a tensor of binary complete intersections
by the independent partial derivatives of degrees d-1,
so 0<=s_j<=2d-4. For k_j=0 there is only s_j=d-2;
for k_j=1 only s_j=d-1; for k_j=-1 only s_j=d-3.
Consequently the sector lies entirely in middle Hodge type
(p,p) exactly when the numbers of +1 and -1 blocks agree.
The Hodge decomposition is respected by all character
projectors, so no other sectors contribute.

Every such balanced pattern has actual algebraic sources.
Pair each +1 block with a -1 block. For a pair j,l take the
smooth surface S={P_j+P_l=0} in their four coordinates.
The sector (1,-1) in primitive H^2(S) and its conjugate
(-1,1) consist entirely of (1,1) classes by the same residue
calculation. Their sum is defined over Q because for
3,4,6 the only units are +/-1. Hence Lefschetz (1,1)
supplies actual divisors spanning the sector after extension
of scalars to Q(zeta_d). For each zero block use the primitive
H^0 of its d roots, generated by differences of points.
Apply the actual iterative geometric join from Section 1
to these factors (surfaces and zero-dimensional hypersurfaces).
Every join homomorphism is equivariant and injective by (3).
The final subspace in the specified character has dimension

    (d-1)^(number of zero blocks) (d-2)^(number of nonzero blocks),

as the factors have dimensions d-1 and (d-2)^2. This is exactly
(5), so actual joined cycles span the entire character sector.
The rational cycle-class image is a rational subspace;
containment after cyclotomic scalar extension implies
containment over Q. This proves actual source closure even
in these exceptional degrees, without assuming specialization
of an arbitrary algebraic cycle along its Hodge locus.

## 6. Result and exact owner GST landing

For every d>=2 and p>=1, on a very general smooth split binary
hypersurface X of dimension 2p, every rational Hodge class is
algebraic. The nonmiddle classes are ambient by weak Lefschetz
and duality; the middle ambient class is H^p, and Sections
4-5 give all primitive classes. The d=2 case follows already
from the grid rank 1 (or the usual quadric computation).

The exact primitive rational Hodge dimension at such a parameter is

  n(p,d)=(d-1)^(p+1), d not in {3,4,6};
  n(p,d)=sum_(r=0..floor((p+1)/2))
      binom(p+1,2r) binom(2r,r) (d-1)^(p+1-2r) (d-2)^(2r),
      d in {3,4,6}.

The primitive source frames are complete and give normalized
positive Gram inverses. Invoke the branch's mathematical
strict converse (universal-strict-converse.md) on the ORIGINAL
X: it builds the single realized native orbit word from actual
algebraic classes and complementary probes in every codimension.
Thus the original GST law holds on this family for canonical
Betti data. The universal quantifier over all smooth projective
X is not discharged; exceptional special parameters with
additional Hodge classes outside the described sectors are
not covered. No change to GSTHodgeProofSpine.GSTHypothesis.

Related owner modules: GSTCardinalHilbertComponentSource,
GSTAllNConnectedCurvatureBirth, GSTActualXHodgeResidualProjection,
GSTHodgeOrbitFrontier, GSTHodgeProofSpine. The geometric join
law (3) is a concrete multiplicative native-source operator;
its injective Gram calculation is independent of the arbitrary-X
source conjecture. Independent-block monodromy uses classical
geometry, explicitly authorized as a supplement to owner mathematics.

## 7. Arbitrary hypersurface extension: faithful original-X return

There is also a version of the construction that retains an
arbitrary original smooth even-dimensional hypersurface A,
without assuming any source on A. Let A={F_A=0} of dimension
2a and degree d, and let P be any smooth binary form of the
same degree, with roots R. Take Y={F_A+P=0}, of dimension
2a+2. Choose an integral vector v in the primitive H^0(R)
with nonzero square; for example, the difference of two
roots has square 2. Define the actual join correspondence

    J_v: H^(2a)_prim(A) -> H^(2a+2)_prim(Y),
    J_v(u)=K(u⊗v).

It has Tate degree (1,1), and from (3)

    integral_Y J_v(u) J_v(u')
        = -d (integral_R v^2) (integral_A u u').       (6)

The map J_v is algebraic as a correspondence even on an
unknown Hodge vector: take the join incidence and multiply
on its R-coordinate by the actual point-difference cycle.
An algebraic primitive projector on A exists unconditionally:
on middle cohomology it is identity minus
(1/d) h_A^a tensor h_A^a, represented by the diagonal minus
that product cycle. (For a=0 the same formula removes the
constant vector.) Define the return as this projector
applied to the adjoint, or transpose, correspondence
J_v^t. Poincare duality and (6) now give the exact relation

    P_A J_v^t J_v(u) = -d (integral_R v^2) u.        (7)

Both directions use actual algebraic operations. In
particular J_v(u) algebraic implies u algebraic, recovered
on the original A with coefficient -1/(2d) for a simple
point difference. Iterating with k binary blocks gives an
injective Hodge morphism with exact adjoint scalar (-2d)^k.
This is a genuine hypersurface analog of the earlier
projective primitive carry, rather than a replacement of
A by a cohomology surrogate.

For d not in {3,4,6}, there is a stronger equivalence.
Keep A completely fixed, of arbitrary smooth equation,
and vary only k added binary forms independently. On
very general such Y, Section 3 gives finite orbit for
rational Hodge vectors under these k variable braid
factors. Section 4 excludes EVERY nontrivial character
in an added binary block. The diagonal-invariance
condition then forces the A-block character to be zero.
Its affine Milnor invariant sector is precisely the
primitive middle cohomology of A by the free cover and
Gysin argument. Thus the full surviving sector is

    H^(2a)_prim(A) tensor H^0_prim(R_1) tensor ...
                       tensor H^0_prim(R_k)    (Tate twist k).

Indeed the iterated geometric join maps equivariantly into
this sector, is injective by (3), and the two dimensions
are equal by Sebastiani-Thom. Every factor after the first
has pure Hodge type (0,0), so the middle rational Hodge
space on Y is exactly the image of the Hodge space on A
under these root-grid joins. Its dimension is

    dim Hdg_prim^a(A) * (d-1)^k.

Taking rational root-difference bases proves both
implications, by joins in the forward direction and
(7) in the reverse direction:

    Hodge algebraicity on A iff Hodge algebraicity on Y
    iff the original GST orbit law on Y (canonical data).

The first equivalence uses the usual ambient class fact for
all nonmiddle even cohomology of a smooth hypersurface.
For d=3,4,6 the adjoint return (7) still holds on all
parameters, but there can be extra balanced-character
sectors, so the stronger equivalence needs their separate
control. For arbitrary A this result preserves, rather
than resolves, the missing Hodge sources. It provides an
exact geometric original-X return that can be used in
further attacks without hiding the original source gate.

## 8. Independent arithmetic checks

Python companion gst-split-binary-monodromy-check.py verifies
all degrees 2..20 and block counts 2..13. Its independent
character convolution gives primitive Betti dimension
((d-1)^(2p+2)+(d-1))/d. Its degree-counted Jacobian polynomial
checks the exact general-parameter Hodge ranks. The braid
calculation checks each nontrivial character over a field
containing a primitive root of degree d, including the common
kernel and adjacent-difference propagation; the proof over C
is Section 2, not the finite-field test. Exact rational Gram
matrices and difference determinants are verified for
(d,number of blocks)=(2,3),(3,2),(3,3),(4,2),(5,2).

Wolfram Language independently evaluated the balanced
coefficient formula, with exact integers, and agreed:

| degree | p=2 | p=3 | p=4 | p=5 |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 1 | 1 |
| 3 | 20 | 70 | 252 | 924 |
| 4 | 99 | 609 | 3843 | 24689 |
| 5 | 64 | 256 | 1024 | 4096 |
| 6 | 605 | 6961 | 81525 | 973545 |
| 7 | 216 | 1296 | 7776 | 46656 |
| 8 | 343 | 2401 | 16807 | 117649 |
| 9 | 512 | 4096 | 32768 | 262144 |
| 10 | 729 | 6561 | 59049 | 531441 |

These denominators describe full primitive Hodge ranks only
under the very-general hypothesis. They are not percentages
of the universal conjecture.

## 9. Direct return to the owner's integral nodal-cut target

Assume p>=2. The branch's smooth degeneracy-source theorem
(gst-smooth-degeneracy-source.md, Sections 2, 3 and 7) converts
any finite actual Chow frame into smooth middle centers, and
then one integral nodal cut whose stable-base image detects
exactly the actual algebraic period span. On every very
general split binary X above that span is the entire rational
primitive Hodge space. Thus the corrected nodal existence
statement from the owner holds on these original X, with one
common cut for the whole Hodge space, in every degree d>=2:

    for every sufficiently large m there exists integral
    nodal D in |mH| with node set S such that
    Hdg_prim^p(X) -> H^(2p)(Z_S,Q) is injective.

Here Z_S has exactly the branch's stable-base-image definition,
not a chosen cycle relabeled as the node set. The proof uses
an actual Chow frame, the smooth degeneracy construction,
and then the simultaneous transverse-center cut theorem.
In degree two or d not in {3,4,6}, there is a simpler explicit
pointwise construction using a single plane grid center:

    m >= 4p(d-1).

For every nonzero rational primitive Hodge alpha, some grid
plane Z has nonzero alpha-period by the full Gram rank and
positive definiteness. Take a general D in |I_Z(mH)|. The
ideal of Z on X is generated by the linear equations of the
plane, so I_Z(mH) and I_Z^2(mH) are globally generated for
m>=2. The first system separates points and tangent vectors
off Z for m>=2, by multiplying a nonvanishing base generator
by linear sections. Bertini then gives an integral member
smooth off Z. Along Z the first normal derivative of D is a
section of N^*_(Z/X)(m); the family of these sections spans
every fiber of this rank-p bundle. General choice yields a
regular zero scheme (dimension zero), and the usual mixed
normal/tangent Hessian at a transverse zero is invertible.
Thus all singularities are ordinary double points and there
are precisely

    s(m) = integral_Z c_p(N^*_(Z/X)(m))
         = sum_(j=0..p) (m-1)^(p-j) (d-1)^j.        (8)

Indeed the dual normal sequence twisted by m gives Chern
polynomial (1+(m-1)t)^(p+1)/(1+(m-d)t); its degree-p
coefficient is the sum in (8), including m=d by the
polynomial formula. Normality follows from the isolated
singularities and p>=2; no integral surface assertion is made.

We can certify the stable-base image with a concrete bound.
The normal sequence on the plane is

    0 -> N -> O(1)^(p+1) -> O(d) -> 0.

The map is given by p+1 forms of degree d-1 with no common
projective zero because X is smooth along Z. The exact Koszul
complex of this basepoint-free map shows its kernel N(d-2)
is globally generated: after twisting the surjection
O^(p+1)->O(d-1), its syzygy bundle twisted by d-1 is a
quotient of a trivial bundle via the elementary Koszul
syzygies. Set c=d-2. Contracting the normal derivative by
sections of N(c) generates the ideal of S inside Z twisted
by m+c, because the derivative has regular zero scheme S
and those sections generate the bundle fiberwise. Thus on
the blowup of Z along S, (m+c)h-sum E is nef (indeed globally
generated). For any k>=1, if a section of I_S^(2k)(kmH)
were not identically zero on Z, its proper restriction
would be an effective divisor with class

    km h - sum_s mu_s E_s,   mu_s>=2k.

Intersect with the nef class above to power p-1. As in the
branch's stable-base theorem, using point-blowup intersections
this yields

    0 <= k [m(m+c)^(p-1) - 2s(m)].                  (9)

But m>=4p(d-1) implies (1-1/m)^p>=1-p/m>=3/4.
The binomial expansion and binom(p-1,i)<=(p-1)^i give
(1+c/m)^(p-1)<=1/(1-(p-1)c/m)<=4/3. Hence

    2s(m)/m^p >= 2(1-1/m)^p >= 3/2 > 4/3
                >= m(m+c)^(p-1)/m^p.

This contradicts (9) for all k>=1 simultaneously. Every
such section therefore vanishes on Z. Conversely outside
Z, the globally generated I_Z^2(mH) gives a section
nonvanishing at the chosen point, and its k-th power
belongs to I_S^(2k)(kmH). Thus the stable-base image on X
is exactly Z: all exceptional points in the node blowup
map into Z already. Since integral_Z alpha is nonzero,
alpha|Z_S is nonzero. This gives the actual original
quantifier over all primitive targets for this newly
closed family and a uniform concrete m bound for the grid
sector. For degrees 3,4,6 the other sectors are also closed
by the more general simultaneous theorem above.

This is specifically the owner nodal-cut objective, not
merely a proof that a smooth subvariety exists somewhere on
an auxiliary carrier. The general-X quantified detector
remains the same goal.
