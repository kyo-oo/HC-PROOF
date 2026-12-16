# Exact strict GST through classical graph representations

Checkpoint: b7910e38c0163a0c2e232d41eae07fe4a9f44e0d.
The preceding proof-spine workflow 47580014014 completed successfully.
This round uses classical invariant theory together with the original GST
word, not the multiplicity-corrected aggregate category. The geometric
scope is stated exactly; none of the arguments proves arbitrary-X source
birth.

## 1. Single-fold theorem for multiplicity-free graph representations

Let X be smooth projective connected over C, W=W_p(X) its canonical
finite-dimensional rational Hodge space, z the class of an actual native
cycle, and S the rational linear span of pushforward actions of algebraic
self-isogenies (when X is abelian). Every generator is an individually
realized, left-finite graph: left projection is the identity. The
cohomological action is the ordinary pushforward, so no reduced-fiber
multiplicity issue occurs.

The span S is a unital Q-algebra: composition of graph pushforwards is
the graph pushforward of a composition. Suppose its complexification
acts on W_C as a direct sum of pairwise nonisomorphic irreducible
modules U_j, each appearing once. The semisimple density theorem
(Burnside and the Artin-Wedderburn decomposition) gives

    S_C = direct product_j End_C(U_j).

Indeed the radical of S_C acts trivially on every simple summand and,
as S_C is a faithful operator algebra, vanishes. The distinct simple
modules account for the full matrix factors. This statement is false
for repeated copies of an irreducible; that case is excluded explicitly.

Suppose the projection z_j into every U_j is nonzero. Choose a basis
of each U_j in which z_j has every coordinate nonzero (any nonzero
vector can be carried to the all-ones vector by a basis change).
Choose distinct complex eigenvalues for all basis elements across all
blocks. The block-diagonal operator T_C with these eigenvalues belongs
to S_C. The cyclic determinant of z under T_C is a nonzero product
of seed coordinates and the Vandermonde determinant.

Choose a Q-basis A_1,...,A_s of S. In any fixed rational basis of W,
the polynomial

    P(t_1,...,t_s) = det[z,Tz,...,T^(dim W-1) z],
    T=sum_i t_i A_i

has rational coefficients and is not the zero polynomial because
T_C provides a nonzero value. Q is infinite, so some rational tuple
has P != 0. This is also constructive finite search: enumerate
integer tuples until the determinant is nonzero.

By definition each A_i is a finite rational sum of actual graph
operators. Flatten the sum for T to a single ORIGINAL
RealizedCorrespondenceWord. Iterate T_nat on the SAME native z;
the exact GST commuting square produces all orbit classes.
Thus the original IsKrylovCyclic and the old Hodge landing hold.

No assertion that the other Hodge basis vectors are algebraic was
used. A full matrix algebra is the special case with one simple
summand. If a multiplicity r>1 occurs, a single operator on that
isotypic block has minimal polynomial degree at most dim U, smaller
than r*dim U; no cyclic vector exists there. This is a sharp
obstruction to the graph-only strategy, not to all finite
correspondences.

Lean assembly: GSTHodgeOrbitFrontier.lean now proves
word_of_mem_realized_span, weight_of_realized_span_cyclic_fold,
and weight_of_full_realized_span. The latter chooses a basis starting
with the native seed and constructs the nilpotent GST successor,
not a preselected set of algebraic basis cycles. The classical
representation-theoretic and canonical geometry comparisons below
are mathematical proofs, not claimed to be implemented in Mathlib.

## 2. All powers of full-symplectic abelian varieties

Let A be a polarized abelian variety of dimension g with
Hodge group Hg(A)=Sp(V), V=H^1(A,Q) with its symplectic form.
Let X=A^r, W_0=Q^r, and n=gr. For all p with 0<=p<=n,

    H^(2p)(X,Q)=wedge^(2p)(V tensor W_0),
    W_p(X)=(wedge^(2p)(V tensor W_0))^Sp(V).

These equalities are the Kunneth/exterior-algebra computation of
the cohomology of a complex torus and the characterization of
rational Hodge classes as Hodge-group invariants.

Over C, the skew Cauchy identity decomposes this into

    direct sum_{lambda subset (r^(2g)), |lambda|=2p}
       S_lambda(V_C) tensor S_{lambda'}(W_0,C).

Here lambda is a partition, lambda' its transpose, S_lambda the
Schur functor. The classical symplectic branching rule (equivalently
the GL(2g)/Sp(2g) spherical highest-weight characterization)
says dim (S_lambda V_C)^Sp=1 exactly when every column of lambda
has even length, and zero otherwise. Equivalently consecutive
rows lambda_(2i-1)=lambda_(2i). Hence the surviving Hodge
representation under GL_r is multiplicity-free: the lambda'
are distinct and each is an irreducible GL_r representation.

All integer matrices with nonzero determinant define genuine
self-isogenies of A^r. Their pullbacks act through the indicated
GL_r representation, up to transposition convention. Such
matrices are Zariski dense in GL_r,C: any polynomial vanishing
on all nonsingular integer matrices vanishes identically.
Their pushforward span agrees with the pullback span:
f_* = deg(f)(f^*)^(-1), and a positive integer multiple of the
rational inverse of f is an actual isogeny g. On H^(2p),
g_* is a nonzero rational multiple of f^*. This uses the
canonical pull-push degree identity. Thus the graph algebra has
the exact multiplicity-free structure of Section 1.

### One native seed hits every block

Use only the actual product polarization divisor theta of X,
and its algebraic p-fold intersection z=cl(theta^p).

The symplectic first fundamental theorem of invariant theory
states that invariant tensors are generated by pairwise
symplectic contractions. Antisymmetrizing the tensor algebra
shows that the invariant exterior algebra is generated by its
degree-two invariants: a pairing of any 2p tensor positions
becomes a product of p degree-two invariants after reordering
and antisymmetrization. The degree-two invariants identify with
Sym^2 W_0,C, and the product polarization corresponds to a
nondegenerate symmetric form (matrix I in product coordinates).

The GL_r,C orbit of I is the open set of nonsingular symmetric
forms, by congruence of invertible symmetric matrices over C.
The span of their p-th powers equals the degree-p image of the
symmetric algebra on Sym^2 W_0,C: a linear functional
annihilating these powers gives a homogeneous polynomial
vanishing on a dense open set, hence vanishing identically;
polarization of that polynomial kills every mixed product.
By FFT this image is all W_p,C.

Zariski density of actual isogenies shows that the span of
their pullbacks of theta^p is already all W_p,C. Equivalently,
the projection of z into every irreducible summand is nonzero.
Section 1 applies and produces ONE finite rational word of
individually realized graphs with a spanning orbit.

**Theorem:** for every full-symplectic polarized A, every r>=1,
and every weight p, the strict original GST condition holds
mathematically for X=A^r. For p>gr the Hodge space is zero and
the zero cycle/word suffices. No Hodge conjecture premise is
used. This includes every power of a non-CM elliptic curve.

The proof uses the classical invariant theory itself to show
that a *single actual seed* has the required orbit, rather than
assuming that Hodge classes are already generated by cycles.

## 3. All powers of every CM elliptic curve

Let E be a CM elliptic curve with endomorphism field K imaginary
quadratic. Let X=E^r. The complexification of H^1(E,Q) is the
sum of two Hodge-group eigenspaces U_+, U_- of weights +1,-1.
Therefore

    W_p(X)_C = wedge^p C^r tensor wedge^p C^r.

The rational algebraic endomorphism group GL_r(K) acts, under
the two embeddings of K, through GL_r(C) x GL_r(C), and this
representation is irreducible. Actual isogenies are the
nonsingular matrices in M_r(End E). Their images are Zariski
dense in GL_r(C) x GL_r(C), because writing entries as a+b*tau
with a,b integers, the pair of conjugate embeddings is an
invertible complex linear change of variables on the affine
space of two matrices. A polynomial vanishing on this
integer lattice off the determinant hypersurfaces is zero.

By Burnside the complex graph algebra is the full End of this
Hodge space, and equality descends to Q by dimension. The
product polarization theta gives the nonzero native seed
theta^p for 0<=p<=r (its top intersection is positive).
The full-span GST shift theorem applies directly.

**Theorem:** for every complex elliptic curve E (CM or non-CM),
all r>=1 and all p>=0, the strict original GST law holds
mathematically on E^r using only graphs of algebraic isogenies
and one actual polarization seed. The old Hodge implication
then applies on exactly those varieties. No use of a
multiplicity-corrected letter or assumption of source
surjectivity occurs.

## 4. Further extension: powers of a fixed special-unitary Weil variety

For a fixed Weil-type polarized abelian variety A with
End^0(A) containing an imaginary quadratic K, suppose
Hg(A)_C is SL_d acting on U+U*, where dim U=d is even and
the two summands correspond to the embeddings of K. The
classical Weil sector is wedge^d U + wedge^d U*.
Assume its two-dimensional rational Hodge subspace has an
actual nonzero algebraic class e and that the indicated
Hodge group is exact. A K-endomorphism with distinct d-th
powers of its two embeddings generates both complex
determinant directions from e. Such an endomorphism exists:
the equality of those d-th powers is a proper polynomial
condition on K, so an integral element outside it suffices.

On A^r the Hodge-group invariants decompose by skew Cauchy
in each summand. For partitions lambda,mu padded to d
rows, the corresponding invariant multiplicity is

    dim Hom_SL_d(S_mu U,S_lambda U),

equal to one iff lambda_i-mu_i is constant in i, zero
otherwise. Each pair of surviving Schur functors on the
two multiplicity spaces occurs once as a representation of
GL_r(C) x GL_r(C). The same integer-lattice density as above
proves the graph span is multiplicity-free.

The first fundamental theorem for SL_d generates tensor
invariants by evaluation pairings and determinant tensors.
Antisymmetrization gives the exterior Hodge invariants as
products of degree-two evaluation classes and the two
families of degree-d determinant classes. These are actual
algebraic classes: pullbacks of theta and e along the
homomorphisms A^r -> A with coefficients in End(A)
generate the relevant degree-two and degree-d spaces over
C. For degree two the coefficient tensors c_+ tensor c_-
span by density; for degree d the powers c_+^d or c_-^d
span Sym^d by polarization. The two determinant directions
can be separated using the actual K-endomorphism above.
Products of pullback cycles remain actual cycles.

Consequently the classes so obtained span all W_p,A^r over
Q (full span after complexification implies full rational
span). Choose a rational linear combination of these native
cycles whose class has nonzero projection on every complex
irreducible block; finitely many proper linear subspaces
cannot cover the rational source span. Section 1 constructs
a single strict GST word.

This extends the previous three-channel example to all
powers of the discriminant-one Weil varieties satisfying
the specified SL_d Hodge-group condition, using the
classical algebraicity theorem already recorded in the
repo for the initial e. It does not supply that initial
exceptional direction for unspecified discriminants or
under different Hodge groups.

## 5. Exact boundary

The universal target ranges over smooth projective X, not
only torus cohomology with an isogeny group. For general X
there need not exist a graph representation with the above
density or multiplicity-free property. Even the existence
of many self-maps is not guaranteed. The theorem does
not infer higher primitive algebraicity on arbitrary X
from these solved families. The original target is not
replaced by a graph-only conjecture, either.

## 6. Arbitrary products of elliptic curves and isogenous varieties

The preceding result extends from powers of a single elliptic curve
to every abelian variety isogenous to a product of elliptic curves.

First combine isogenous factors into powers E_i^(r_i), with the
E_i pairwise nonisogenous. Their Hodge group is the product of
their Hodge groups. Here is the independence argument in this
particular setting. Each non-CM E_i has Hodge group SL_2 over Q;
a connected subdirect product of these simple factors has
diagonally linked factors only when the corresponding rational
Hodge structures of weight one are isomorphic. Indeed the
Lie-algebra Goursat lemma provides an isomorphism between linked
sl_2 factors, and automorphisms of split sl_2 are induced by
PGL_2(Q). Thus the two standard representations are equivalent,
and their Hodge-circle actions agree under that equivalence.
A rational Hodge isomorphism on H^1 of elliptic curves induces
an isogeny (clear denominators to obtain a complex-linear lattice
map). This is excluded by the choice of E_i.

The CM factors have norm-one one-dimensional tori of their
imaginary quadratic fields K_i. If two such fields coincide,
their complex elliptic curves are isogenous; hence the K_i are
distinct. The rational character modules of these tori are the
distinct nontrivial quadratic characters of the Galois group
of the compositum of all K_i. A connected subtorus surjecting
onto each such factor must be their full product, since these
irreducible character spaces are pairwise nonisomorphic.
A semisimple SL_2 factor has no nontrivial torus quotient.
This proves the stated product Hodge group, using the connected
Hodge group and its surjections to each factor.

Consequently W_p of the product decomposes as

    direct sum_{sum p_i=p} tensor_i W_(p_i)(E_i^(r_i)).

There are no odd-degree invariants of the individual factors,
because their Hodge groups contain -I. Each tensor factor
in the displayed sum is irreducible for the corresponding
complex endomorphism group (Sections 2 and 3, with g=1).
The tuple of degrees 2p_i distinguishes the summands by the
independent central dilations in the factor groups. Hence the
whole graph representation remains multiplicity-free.

Take the product polarization theta=sum theta_i. Its p-th
power projects onto the indicated degree tuple with coefficient
p! / product_i p_i! times tensor_i theta_i^(p_i). Every such
projection is nonzero. The multiplicity-free theorem therefore
constructs an original strict graph word for the entire weight,
including all mixed-factor channels, not just individual factors.

Finally an isogeny F:X -> B from an abelian variety X to this
product identifies rational cohomology and the Hodge spaces.
It conjugates End^0(B) to End^0(X); any rational conjugate of an
isogeny can be multiplied by an integer to give an actual isogeny
of X. On a fixed cohomological degree this scales pullback by a
nonzero rational scalar and so preserves the graph action span.
Use the actual polarization F^*theta on X. The graph theorem
applies to X with the transported nonzero projections.
This is an all-dimensions, all-weights strict GST family result.

## Products of projective spaces and the quadric test

Let X be a product of projective spaces of positive dimensions m_i. Write
u_i for the hyperplane divisor on the i-th factor and h=sum u_i. Choose
pairwise distinct primes q_i. On the i-th factor raise all homogeneous
coordinates to the q_i-th power. The product f is finite and its forward
graph is a single strict GST letter. On the canonical cohomology basis
u^a (0<=a_i<=m_i, sum a_i=p), pullback multiplies by prod q_i^{a_i}.
The push-pull formula for a finite map therefore gives the pushforward
eigenvalue e_a=prod q_i^{m_i-a_i}. Unique factorization separates all e_a.

The native seed is a general complete intersection of p divisors of
class h. Its coefficient at u^a is the positive multinomial c_a=p!/prod a_i!.
For every prescribed alpha=sum t_a u^a, interpolate the rational polynomial
P of degree less than the number of indices a with P(e_a)=t_a/c_a.
Then P(f_*) applied to the seed is an explicit rational cycle of class
alpha. The seed is cyclic under the single graph in every nonzero
weight, and the zero weights admit the zero seed. This constructs the
original single-word law for the canonical geometry of these X.
For X=(P^1)^6 and p=3, Wolfram computed the rank of the matrix
(6 e_a^j), 0<=j<=19, as 20 for q=(2,3,5,7,11,13).

On a smooth quadric fourfold the two middle plane classes a,b satisfy
h^2=a+b. Every self-morphism preserves Q h^2 by pushforward. Indeed a
nonconstant endomorphism has pullback h=d h for d>0 by Picard rank one,
is finite by ampleness, and multiplies h^2 by deg(f)/d^2 under pushforward.
A constant endomorphism kills this degree. Thus the hyperplane-square seed
misses a-b for every word in self-map graphs. A plane in one ruling and
an orthogonal automorphism interchanging the two rulings give the two
basis vectors as successive orbit terms. The primitive source is explicit.

## Smooth quadric bundles and extraction of the ruling coefficient

Let B be smooth connected complex projective. Let f:Y->B be a smooth
bundle of quadrics of dimension 2m, m>=1, cut out in the projectivization
of a rank 2m+2 vector bundle by a fiberwise nondegenerate quadratic form
with values in a line bundle. Write h=c1(O_Y(1)). The two components of
the Fano space of maximal planes form an etale double cover S->B,
possibly disconnected. Put Y'=Y x_B S, let g:Y'->S be its projection,
let pi:Y'->Y be the cover, and let tau denote its deck involution.
Locally the quadratic bundle is orthogonally trivial in the etale topology.
Over S one component F of the relative space of maximal planes is selected.
Its fiber has dimension d=m(m+1)/2. Its universal incidence I->F is a
projective m-plane bundle with proper evaluation e:I->Y'. Let eta be the
relative Pluecker class and t its positive d-th power degree on a fiber
of F->S. Pull eta back to I. The rational algebraic class
a=e_*(eta^d cap [I])/t in codimension m restricts to the class of a
plane in the selected ruling. This follows by integration along the
parameter space on each fiber, where all planes of a ruling are
homologous. The opposite ruling is represented by tau^*a. Put v=a-tau^*a.

The classical cell decomposition of a smooth even quadric gives the
fiber basis 1,h,...,h^{2m},v. In middle degree, writing a,b for the two
plane classes, h^m=a+b and integral a h^m=1. The normal sequence of a
plane in a quadric gives c(N)=(1+h)^{m+1}/(1+2h), whose top coefficient
is (1+(-1)^m)/2. Therefore integral (a-b)^2=2(-1)^m.
Leray-Hirsch applied with the global classes above makes H*(Y',Q)
a free H*(S,Q)-module on this fiber basis.

Here is an explicit extraction that accounts for twisting of the bundle.
For 0<=i,j<=2m form the matrix M_ij=g_*(h^{i+j}) in H*(S,Q). It is
zero below the degree threshold i+j=2m, with 2 on the anti-diagonal.
After reversing columns it is triangular with invertible diagonal, so
M^{-1} has rational algebraic entries given by finite triangular
substitution. Write b_i=g_*(h^i v), c=M^{-1}b and set
v0=v-sum_j h^j g^*c_j. All these operations are on algebraic cycles
or their rational classes. Each c_j has codimension m-j, is
anti-invariant, and has zero restriction at a point (in degree zero use
the fiber identity integral h^m v=0). Thus v0 has the same fiber
restriction as v. By projection formula g_*(h^i v0)=0 for all i and
g_*(v0^2)=2(-1)^m in H^0(S,Q).

For any prescribed rational (p,p) class alpha on Y, set x=pi^*alpha.
The following equalities compute its unique coefficients in the
adjusted Leray-Hirsch basis:

    (b'_j)_j = M^{-1}(g_*(h^i x))_i,
    w = (-1)^m g_*(v0 x)/2,
    x = sum_j h^j g^* b'_j + v0 g^*w.

Indeed multiplying by each h^i and pushing gives the first equation.
Multiplying by v0 and pushing gives the second. Together these equations
uniquely recover the coefficients by the basis theorem. The b'_j are
deck invariant of Hodge type (p-j,p-j). The class w is anti-invariant
of type (p-m,p-m). Negative or out-of-range degrees give zero.

If dim B<=3 then every such coefficient on the smooth projective S
has a rational algebraic representative. In degrees zero and top this
follows componentwise, and in degree two it follows by Lefschetz (1,1).
The other case is codimension two on a threefold: hard Lefschetz
identifies it with an ample class times a rational (1,1) class.
Use representatives in the displayed sum, multiply by the actual
algebraic h,v0 and push to Y by pi_*/2. The resulting rational cycle
has class alpha since pi_*pi^*=2. This produces all prescribed classes
in all weights, including on a bundle with monodromy swapping its rulings.
The branch's classical arbitrary-X strict converse then supplies the
single-word GST law for canonical data on each such total space.

For arbitrary base B the invariant coefficient b'_0 can already be
any Hodge class on B, pulled to S. In fact for alpha=f^*gamma the
coefficient formula reads b'_0=gamma|S, b'_j=0 for j>0, w=0.
An algebraic realization of this pullback would recover gamma by
f_*(h^{2m} f^*gamma)/2. Taking quadric bundles over an arbitrary target
therefore preserves the original source question in that summand.
The family construction and this test are classical derivations. The
Lean orbit transport and implication are recorded in GSTHodgeProofTransport.lean
and GSTHodgeProofSpine.lean.
