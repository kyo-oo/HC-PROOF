# GST tensor D-fold: source birth from connected powers, not a pre-existing seed

Base: 6e8d8742d6f2edf6045cb729dbb0957ffcf53dfa.
Status: exact mathematical source-production theorem for actual tensor cycles.
The original G0/G2 definitions and strict compiler are unchanged. The input is
an actual cycle on a higher Cartesian power, not a guessed cycle on X or a
surrogate native carrier. The universal supply of these tensors is a separate
geometric question. This route extends the owner's coprime wave fusion from
one-leg source words to multi-leg source words.

## 1. The geometric D-fold operations

Let X be smooth projective complex of dimension n=2p, p>=1. Put
W=Hdg^p_prim(X,Q), Q(x,y)=(-1)^p integral_X xy. By Hodge--Riemann Q is
positive definite on W_R. Let sigma=(-1)^p. A genuine k-leg input is a
rational algebraic cycle T on X^k of codimension kp whose *entire*
Betti class belongs to W^(tensor k), under the Kunneth embedding. We use
the same letter for its class. We do NOT assume an algebraic projector onto
W, or that a tensor factor is algebraic. The condition on the entire class
is essential: an arbitrary Kunneth component of an algebraic cycle is not
automatically algebraic.

The following are actual Chow operations:
* Cartesian product, rational linear combination, factor permutation.
* For two selected legs, pull back along their diagonal X -> X x X,
  then proper pushforward forgetting that common factor.
* Multiply by sigma on each contraction, so the Betti contraction is Q.

Indeed the diagonal is a regular embedding and all powers are smooth.
The cycle class commutes with refined pullback, products and proper
pushforward. For pure middle tensor x_1 x ... x x_k the operation
returns Q(x_i,x_j) times the external product of the surviving factors.
The codimension decreases from kp to (k-2)p: diagonal pullback preserves
codimension and pushforward subtracts n=2p. Repeated contractions can
be carried out separately; there are no odd cohomological signs.

A one-leg output is therefore an actual codimension-p cycle on X.
This is new source birth in the original native Chow group, not a
numerical guess of an element of its image.

## 2. Self-generated algebraic projector (no projector premise)

Take a finite family of actual tensors T_a, of arities k_a>=1. Define U
to be the smallest rational subspace of W such that every T_a belongs
to U^(tensor k_a). Concretely U is the span of all one-slot partial
evaluations of the tensors against arbitrary rational covectors in the
other slots. This description proves minimality and existence: in a
basis extending a basis of U, any component outside U in any slot
vanishes. The covectors in this definition are not asserted to be
algebraic and are not used to make a cycle.

For each slot i of T_a form two copies of T_a, pair all slots except
slot i in the two copies using Q, and call the remaining two-tensor B_ai.
It is an actual cycle on X^2 by section 1. Interpret B_ai as an
endomorphism A_ai by Q on its first slot. To implement this as an
ordinary algebraic correspondence, multiply its Chow class by sigma.
Set A=sum A_ai. In a real Q-orthonormal basis, unfold T_a as a matrix M_ai
(rows=slot i; columns=all other slots). Then A_ai=M_ai M_ai^t. Hence

    Q(Au,u) = sum_(a,i) ||M_ai^t u||^2,
    ker(A|W) = U^perp,
    im(A|W) = U.

In particular A|U is invertible. The actual correspondence has zero
Betti action on degrees other than n, because B_ai is pure of bidegree
(n,n). On all H^n(X,Q) it kills the cup-orthogonal complement of U:
every B_ai has both legs in U. This complement splits off since Q on
U is positive definite. We have therefore also computed its full Betti
image and kernel, not just its action on Hodge classes.

If U != 0 let f(t)=charpoly(A|U) (rational, f(0)!=0). The polynomial

    P(t) = 1 - f(t)/f(0)

has P(0)=0 and P(A)|U=id by Cayley--Hamilton. Thus P(A) is an actual
algebraic correspondence with full Betti action the projector onto U,
zero in every other degree. It is a projector in Betti realization,
not asserted to be an idempotent in Chow modulo rational equivalence.
As a cycle its entire class is sigma times the inverse Q tensor C_U
on U; therefore C_U is an actual two-leg tensor. U=0 is vacuous.

This eliminates a previously independent algebraic-projector hypothesis.
In particular *the higher-power input creates its own projector*.

## 3. Exact source space of a finite tensor network

Let G be the common stabilizer of the given T_a in the compact real
orthogonal group O(U_R,Q), with the natural tensor action. Let L be the
Q-span of all one-leg outputs of finite networks of T_a and C_U using
products, permutations and Q contractions. Each such output has a
genuine Chow representative on X. Then

    L tensor_Q R = (U_R)^G.                                   (1)

Proof, inclusion: every tensor operation is orthogonally equivariant,
C_U is fixed by O(U_R), and each T_a is fixed by G.

Proof, reverse inclusion: write E=direct sum_a U_R^(tensor k_a),
t=(T_a)_a. If v is fixed by G, the map on the compact orbit O(U_R)t
given by F(gt)=gv is well-defined and continuous (compact group to
Hausdorff orbit is a quotient map). Coordinate polynomials on E
separate points, contain constants, and form an algebra; the real
Stone--Weierstrass theorem gives polynomial maps P approximating F
uniformly on the orbit. Average

    P_eq(x) = integral_(g in O(U_R)) g^(-1) P(gx) dg

against normalized Haar measure. This is an equivariant polynomial
map, on the same finite set of monomials after linear substitution.
At x=t it approximates v, since the norm is orthogonally invariant.

For completeness, the needed orthogonal tensor invariant statement
can be seen directly by averaging basis tensors, rather than assuming
a new GST axiom. An orthogonal Haar matrix has columns sampled
successively uniformly on unit spheres in the complement of previous
columns. For any fixed tensor-basis input, reorder its used column
indices by right multiplication with a permutation matrix. Integrate
the last used column conditionally on the earlier columns. Its odd
moments vanish and its even joint moments are scalar multiples of sums
of pairwise products of entries of the orthogonal projector to the
complement. This sphere formula follows by polarizing
E(<s,x>^(2m))=c||proj(x)||^(2m), using rotational invariance in the
complement. The projector entries are delta_ij minus the sum of
products of earlier column coordinates. Expand and repeat. At the
end every averaged tensor is a linear combination of products of
pairwise Kronecker deltas on its free indices. Thus every invariant
tensor is in the span of pair tensors (and odd totals vanish).

Apply this to the coefficient tensors of P_eq, identifying duals with
U_R by Q. More explicitly each homogeneous multi-degree summand is
an equivariant linear map from a tensor product of the input tensor
powers to U_R, hence its coefficient tensor is orthogonally invariant.
The invariant statement gives precisely products, permutations and
pair contractions of the inputs, with C_U for any metric insertion.
So P_eq(t) is in the real span of network outputs. That span is a
subspace of a finite-dimensional real vector space, hence closed.
Taking approximation error to zero gives v in that span. Every actual
network was rational, because Q and all generators are rational.
This proves (1). No infinite sum of algebraic cycles is needed:
finite-dimensionality gives a finite subset of outputs spanning L.

Corollary: if G acts trivially on U, then L=U, by rational rank.
If U=W and G is trivial, the entire primitive Hodge space on this X
has genuine codimension-p Chow representatives. More generally (1)
constructs exactly the fixed subspace, so any nonzero fixed vector
gives a genuine cycle, even if other residual directions remain.
This is an existence theorem; polynomial averaging is not a degree
bound for the actual finite network.

## 4. Finite owner-wave extraction without Haar integration

Suppose the Gram fold A from section 2 has simple spectrum on U.
Work in a real number field K splitting its rational characteristic
polynomial. Its eigenvectors b_i can be chosen in U_K, with
Q(b_i,b_j)=0 for i!=j and Q(b_i,b_i)!=0. The latter follows from the
real embedding and positivity. Polynomial spectral projectors

    E_i = P(A) product_(j!=i) (A-lambda_j P(A))/(lambda_i-lambda_j)

are actual correspondences with K coefficients, each having rank one.
Project all slots of T_a with chosen E_i. A nonzero result is a
nonzero scalar times a pure tensor b_(i1) x ... x b_(ik). Divide by
the scalar in K. Define its parity address r in F_2^dim(U) by counting
occurrences of each index modulo two.

For any finite selection of addresses with sum e_i, take the external
product of their actual pure tensors. The number of each index is
even except i, where it is odd. Contract duplicate indices in pairs
with Q. The surviving class is

    (product_j Q(b_j,b_j)^floor(count_j/2)) b_i.

The product scalar is nonzero. Divide by it: an actual K-coefficient
source for b_i is produced. If the addresses span the whole F_2-space,
this yields every b_i, hence all of U_K. Every rational vector in U
then has a rational cycle representative: express it as a K-linear
combination of these actual cycles, expand into rational coefficients
in a Q-basis of K beginning with 1, and take the 1-coordinate of the
cohomological equality. This uses injectivity of rational cohomology
under extension of scalars, not a descent conjecture.

Sharpness for these generators: signs b_i->(-1)^s_i b_i preserving
every pure tensor are exactly s perpendicular to the address span.
Any network output is fixed by each such sign. Thus coordinate i
can occur in an output iff e_i belongs to the address span.
In fact the stabilizer of the original family is contained in this
sign group because it commutes with A, which has simple spectrum;
conversely those signs fix original tensors by the pure decomposition.
So this finite parity law agrees exactly with (1).

Example: addresses (1,1,0),(0,1,1),(1,1,1) have rank 3 mod 2.
Products of the second and third, all three, and first and third,
respectively, give the addresses e_1,e_2,e_3. These are finite geometric
words with contractions, not a linear orbit seeded on the original X.

## 5. A source can be born even when the first contraction vanishes

For a symmetric cubic T in a Q-orthonormal basis define
A_ij=sum_(k,l) T_ikl T_jkl and v_i=sum_(j,k) T_ijk A_jk.
Here A is the one-slot Gram (the full sum in section 2 is 3A).
Both A and v are actual D-fold outputs if T is an actual pure tensor.
If det[v,Av,...,A^(r-1)v]!=0, the owner cyclic fold is obtained without
postulating a one-leg seed: the displayed v is the seed cycle, and A
is a genuine correspondence.

An exact rational three-dimensional example (not an actual variety):
in lexicographic sorted triple order 111,112,113,122,123,133,222,223,
233,333 take coefficients (1,2,0,-2,1,1,0,1,-2,-1). Directly,

    sum_j T_ijj = 0 (all i),
    A = [[16,-6,-3],[-6,20,-4],[-3,-4,14]],
    v = [-42,14,4],
    [v,Av,A^2v] = [[-42,-768,-15762],
                   [14,516,14424],[4,126,2004]],
    det = 14866200 != 0.

The first trace is zero, yet the cubic Gram-weighted contraction gives
a full cyclic source. This tests a genuinely nonlinear D-fold wave,
not a repeated orbit of an artificially supplied one-leg seed.
The exact Wolfram script is gst-native-tensor-dfold-check.wl.

An odd tensor alone is NOT sufficient: in U={(x,y,z):x+y+z=0}
with the positive Euclidean form, the nonzero symmetric cubic
corresponding to the restriction of xyz is fixed by cyclic coordinate
rotation. That rotation has no nonzero fixed vector on U. Equation
(1), or just equivariance, shows all one-leg outputs vanish despite
a nonzero cubic input. Even-only networks also preserve -id.
These are obstructions to those tensor mechanisms, not counterexamples
to GST on genuine varieties.

## 6. Actual Weil chart: signed cardinal waves, with no projector assumption

Let A be a polarized complex abelian variety of dimension 2p of Weil
type for an imaginary quadratic K, so H^1(A,K) has eigenspaces V_+,V_-
of K-dimension 2p each, exchanged by conjugation, and the Rosati
involution on K is conjugation. Let u,v be nonzero conjugate generators
of wedge^(2p) V_+, wedge^(2p) V_- in H^(2p)(A,K). They span the split
Weil plane W_K. The Weil type condition makes these Tate-type classes
after extension of scalars. They are primitive: the polarization is
in V_+ tensor V_- and wedging it with either top exterior power gives
zero. Similarly Q(u,u)=Q(v,v)=0, Q(u,v)=c!=0 by the exterior algebra
and nondegeneracy of integration. This is the split version of the
positive rational primitive pairing, not a positive pairing on the
individual imaginary eigenlines.

Choose an actual integral endomorphism f=[z] in K with |z|>1 and
z/bar(z) not a root of unity; such elements exist since only finitely
many directions of K have ratio a root of unity, and a positive
integer clears End^0 denominators. Distinct pairs of nonnegative
integers (a,b) give distinct z^a bar(z)^b: equality first gives
a+b=a'+b' by absolute values and then a=a', b=b' by the ratio.
On all cohomology H^*(A,K) the possible eigenvalues of f^* are exactly
z^a bar(z)^b with 0<=a,b<=2p (with multiplicities), by the exterior
algebra of H^1. The eigenvalues at (2p,0) and (0,2p) are simple, and
their eigenlines are u,v in middle degree.

Consequently **both individual Weil line projectors E_+,E_- exist
as actual K-coefficient polynomials in the transpose graph of f**.
No algebraicity of a Weil class is used. Each projector has zero
action on other cohomological degrees; by Kunneth and Poincare
duality its entire correspondence class is a scalar times v x u
or u x v. Thus the balanced pair u x v is itself a genuine
K-coefficient algebraic class. This works for arbitrary Weil
discriminant and all dimensions of Weil type, not just the earlier
three-channel discriminant-one benchmark.

For every k>=1, take an arbitrary actual rational cycle Z on A^k of
codimension kp, and any choice of +/- on its legs. Apply external
products of the actual E_+,E_- to Z. The result is a scalar times
a pure string of u,v, possibly zero. Whenever nonzero, divide by the
scalar (in K), and record the signed address

    w = number_of_plus - number_of_minus in Z.

One may equivalently allow K-coefficient input cycles: if a projected
K-linear combination is nonzero then some rational component before
extension already projects nontrivially. Include w=0 (the actual
balanced pair). Let D be the set of signed addresses of actual nonzero
pure tensors on all finite powers, plus 0. Actual exterior product
adds addresses. Coefficient conjugation and swapping u,v negates them
(the underlying algebraic subvariety is not conjugated). Thus D is an
additive subgroup of Z, say D=dZ for a uniquely determined d>=0.

Contract every possible opposite-sign pair using Q. A tensor of
address w>0 gives c^m u^(tensor w), and one of address w<0 gives
c^m v^(tensor -w); all c factors are nonzero. If d>0, there is an
actual tensor of address d (equivalently a finite Bezout combination of
actual observed addresses). Therefore:

* d=1 iff a nonzero Weil class on A itself is algebraic.
* More strongly, d=1 iff every rational class in the Weil plane is
  algebraic: obtain u by contraction and v by conjugation; rational
  descent as in section 4 produces every rational linear combination.
* For any d>=0, a pure +/- tensor on any power is algebraic over K
  iff its signed address belongs to dZ. Sufficiency uses products of
  u^d or v^d and the balanced pair (if d=0, only balanced pairs).
  Necessity is the definition of D. Thus the single integer d exactly
  classifies the algebraic tensors in all powers of this split plane,
  not just an orbit on A.

The arithmetic certificate on a finite list is the ordinary gcd:
for instance actual pure tensors of weights 2 and 3 would yield the
weight-one class by taking u^3 x v^2, and contracting two pairs,
giving c^2 u. This is a true higher-power-source fusion, rather than
the coprime-polynomial readout from a source already on A.

The classification gives a more surgical search for unknown-discriminant
Weil charts: look for higher-power actual cycles of independently
coprime nonzero weights. Do not assume a nonzero odd weight is enough
when it is divisible by a common d>1. Neither the balanced projector
nor graph-only operations supply a nonzero weight. In particular
the usual divisor/group-law algebra has the following obstruction.
Over K, scale V_+ by t and V_- by t^(-1) as a linear operator on the
cohomological exterior algebra. Polarization/divisor classes of the
mixed type, cup products, pairing, diagonal and graphs of K-linear
endomorphisms are invariant/equivariant for this torus. Hence any
pure Weil tensor generated using those operations from mixed
generators has weight zero (its torus character is t^(2p w)).
This is an obstruction to those specified generators; it does not
assert that all actual algebraic cycles have weight zero.

### 6a. Genuine positive source construction from Rosati anti-K maps

This gives actual geometric inputs to the signed compiler in a
nontrivial class of Weil varieties, without assuming the desired
individual exceptional class. Let s in End^0(A) be invertible,
Rosati-self-adjoint, and satisfy s a=bar(a) s for every a in K.
The polarization identifies Rosati-symmetric rational endomorphisms
with NS(A)_Q, so s defines an actual rational divisor D_s. On rational
homology the polarization alternating form psi pairs opposite K
eigenspaces, and D_s has form psi_s(x,y)=psi(sx,y). Since s swaps
the eigenspaces, psi_s pairs each eigenspace with itself, with no
mixed term. Self-adjointness ensures that psi_s is alternating;
invertibility ensures it is nondegenerate. Both same-sign blocks
are therefore nondegenerate alternating forms. Equivalently on
cohomology cl(D_s)=omega_+ + omega_- with omega_+ in wedge^2 V_+
and omega_- in wedge^2 V_-, each having nonzero p-th exterior power.

The actual cycle D_s^p has nonzero projection by E_+ (and E_-):
its relevant components are the nonzero classes omega_+^p and
omega_-^p. Applying the actual spectral projector, dividing by the
nonzero coefficient, and descending rationally yields the entire
Weil plane on A. Hence d=1 in this genuine class of charts, independent
of its Weil discriminant. In particular on a simple A any nonzero
Rosati-self-adjoint anti-K endomorphism suffices, since it is invertible.
This proof constructs the source from divisors, not from an assumed
Hodge class representative.

There is a second, genuinely multi-leg case. If A has an invertible
Rosati-skew-adjoint anti-K map t (t^dagger=-t), on A^2 the endomorphism

    s = [[0,t],[-t,0]]

is invertible, Rosati-self-adjoint for the product polarization,
and anti-K for the diagonal K action. Apply the preceding divisor
construction on A^2, whose dimension is 4p and whose two K
eigenspaces each have dimension 4p. The power D_s^(2p) has nonzero
projection onto the top plus exterior power of V_+ direct sum V_+.
Under Kunneth this is exactly u x u. Thus **weight 2 has an actual
cycle on A^2**, without assuming that u has one on A. In this case
the unknown integer d divides 2. A single actual nonzero odd address
on any power now suffices, via the signed coprime wave compiler.
This is a real higher-power source supply, not just a numerical model.

For a simple A there is also a sharp check on the tempting plan of
getting an odd address by repeating this block-divisor construction.
Suppose M={anti-K elements in End^0(A)} is nonzero and contains no
nonzero self-adjoint element. Every element of M is skew-adjoint:
its symmetric part is again anti-K and hence zero. Fix t!=0 in M,
invertible by simplicity, and let C be the centralizer of K. Then
M=t C. For c in C, tc is skew, so

    (tc)^dagger=-c^dagger t=-tc, hence c^dagger=t c t^(-1).

The involution on C is therefore also a multiplicative automorphism
(as conjugation by t); since it reverses multiplication by definition
and is injective, C is commutative. A Rosati-self-adjoint anti-K
endomorphism of A^k now has blocks t c_ij where c_ji=-c_ij and
c_ii=0, because each entry of M is skew. Thus its C-coefficient
matrix is skew-symmetric. For odd k its determinant is zero, so
the endomorphism is singular. The top same-sign exterior component
of the associated single divisor power then vanishes. This rules
out the particular odd block-divisor-power construction, not all
actual odd-weight cycles. For simple A with End^0(A)=K the anti-K
space M=0, so neither construction is supplied by endomorphisms.

## 7. Compatibility and application to the unchanged GST target

Section 1 is the actual geometric implementation of source letters on
the permanent finite-support Sigma reserve in GSTPersistentDFold.lean.
The source is returned through a genuine cycle-class commuting
operation; no coordinate-vector preimage is assigned in Betti space.
A one-leg cycle is an eligible native letter of Program.source and
its class is derived by bettiBirth. The Gram operator is a finite sum
of algebraic correspondences so acts on the native group and on Betti
with commuting cycle class, independently of the source. When the
explicit cyclic vector criterion of section 5 holds, it supplies a
single cyclic native seed on the indicated sector (with the usual
geometric/Betti compatibility). In the Weil case a weight-one source
supplies the exceptional seed of GSTCoprimeWaveFusion and the existing
realized forward graph via the polarization-square seed.

For arbitrary X, if a finite family of actual pure tensors on powers
has support U=W and trivial orthogonal stabilizer, sections 1--3
supply every primitive source. The usual lower-codimension induction
and strict compiler in universal-strict-converse.md then apply.
The unresolved universal step is the construction of such actual
symmetry-breaking tensor cycles, or another actual source. Neither
dimensionless address count nor the ability to multiply or contract
diagonals proves that step. The stronger arbitrary-X G2 has not been
claimed here.

## 8. Adversarial proof notes

* Gram construction uses contractions of actual cycles, not a
  cohomological operation with an unproved algebraic inverse.
* Positivity is on the primitive rational Hodge subspace. We never
  infer a positive rational form on all of middle cohomology.
* The inverse polynomial requires zero constant term to kill the
  complementary cohomology, including degrees not n. This is why
  P(t)=1-f(t)/f(0), rather than an arbitrary inverse.
* Haar approximation is used only to prove membership in a finite
  dimensional real linear span of rational outputs. It is not
  interpreted as an infinite algebraic cycle.
* Coefficient extension in the Weil argument is a coefficient change
  in CH with underlying complex variety fixed, not a claim that a
  field extension changes the geometry or discriminant.
* No universal primitive projector, nonzero higher-weight source, or
  source-existence theorem was added as an axiom or as a proof input
  to the original GSTHypothesis declaration.
