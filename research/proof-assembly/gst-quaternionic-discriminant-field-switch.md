# GST quaternionic field-switch source on the same Weil fourfold

Base: e848cd484853e56b4c038697967933d4b5256fb7.
Status: mathematical derivation of an actual source on a substantially
larger endomorphism locus. This is a new route within this branch,
not a claim of historical priority. It does not solve generic simple
Weil fourfolds with End^0=K, or arbitrary smooth projective X.

The previous graph-source QM records (2026-10-18) concern powers of an
indefinite-quaternionic abelian surface. Here the original A need not
be a product: the new case is a fourfold with a **definite**
quaternion action, including the possible simple case. The external
geometric input is exactly the discriminant-one Weil fourfold source
theorem of Floccari--Fu as already recorded and authenticated in
research/records/2026-11-09-gst-entire-wave-cm-curvature-ncohomology-hypothesis-attack.md
and classical-weil-graph.md (arXiv:2504.13607v2).
We use that input, do not claim to re-prove it, and do not assume it
for a field of nontrivial discriminant.

## 1. Quaternionic norm formula for every embedded field

Let A be a polarized complex abelian fourfold. Suppose a definite
quaternion algebra D/Q embeds in End^0(A) and the Rosati involution
restricts to quaternion conjugation, denoted bar. Write V=H_1(A,Q).
Its dimension is 8, so V is a rank-two right D-module (convert the
left endomorphism action to a right action by conjugation). Write
psi for the rational alternating form of the polarization. Thus

    psi(x b,y)=psi(x,y bar(b))       (b in D).

The nondegenerate reduced-trace pairing on D gives a unique
D-valued form h by

    Trd(h(x,y) b)=psi(x,y b)        for all b in D.

It is skew-hermitian: h(xa,yb)=bar(a)h(x,y)b,
h(y,x)=-bar(h(x,y)). Indeed these identities follow by the Rosati
identity, cyclic invariance of reduced trace, and alternation of psi.
Nondegeneracy follows from that of psi.

Diagonalize h over the division algebra D: there is an x with
h(x,x)!=0, for otherwise expanding h(x+y,x+y)=0 forces every entry
h(x,y) to be rational, whereas h(x,yb)=h(x,y)b permits nonrational
values for a nonzero entry. Given nonzero q=h(x,x), replace y by
y-x q^(-1)h(x,y) to orthogonalize. Iterate on the nondegenerate
complement. This gives a D-basis with diagonal pure quaternions
q_1,q_2, both nonzero. Define

    delta = Nrd(q_1) Nrd(q_2) = Nrd(q_1 q_2) > 0.           (1)

Fix ANY embedded imaginary quadratic field K=Q(i) in D, with
i^2=-d, d>0 rational. Choose an anti-commuting j with j^2=-c,
c>0 rational (the orthogonal complement of K among pure quaternions
has such j because D is definite). Then D=K direct sum jK.
Write each q_l=a_l+j b_l with a_l=i r_l for r_l in Q and b_l in K.
The reduced norm is Nrd(q_l)=d r_l^2+c Norm_K(b_l).

The K-valued skew-hermitian form on the corresponding K-basis (1,j)
of a D-summand is the K-component of h, with matrix

    M_l = [[a_l,-c bar(b_l)],
           [c b_l,-c a_l]].

For example q_l j has K-component -c bar(b_l), while -j q_l j
has K-component c bar(a_l)=-c a_l. Consequently

    det(M_l) = c Nrd(q_l),
    det(M_l/i) = -(c/d) Nrd(q_l).

The full K-hermitian form with matrix diag(M_1/i,M_2/i) induces the
same polarization up to its usual imaginary trace factor, since
the reduced trace on D is the field trace of its K-component.
Its determinant is

    (c/d)^2 delta.

Changing the rational normalization of the trace factor, or the
K-basis, changes the determinant by a norm; the signed convention
(-1)^p is +1 for p=2. Hence the Weil discriminant for every such K
is the class of delta in Q^*/Norm(K^*). This formula requires no
generic Hodge-group assumption.

Every K here is of Weil type: on H^1(A,C) the algebra D_C=M_2(C)
acts (contravariantly, hence via its opposite, which is isomorphic).
The Hodge summand H^(1,0), of dimension 4, is a module of two copies
of the standard two-dimensional representation. Each of the two
K-eigenvalues therefore has multiplicity two in H^(1,0), and likewise
in H^(0,1). In particular the discriminant-one hypothesis can be
tested for each of these actions on the SAME A.

## 2. Choose the field that has discriminant 1, without changing A

Let b=q_1 q_2. If b is rational, delta=b^2 is a norm from every K.
If b is noncentral, K'=Q(b) is an imaginary quadratic field inside
the definite D: the discriminant of the quadratic reduced
characteristic polynomial is strictly negative for a noncentral
element of a definite quaternion algebra. By (1),

    Norm_(K'/Q)(b)=Nrd_D(b)=delta.

Hence the Weil discriminant of (A,K') is 1. The polarization and the
underlying A have not changed. This is not a coefficient extension
spuriously changing the original K-discriminant: it is a different
actual field of algebraic endomorphisms of the same variety.

The already recorded Floccari--Fu result for discriminant-one Weil
fourfolds now supplies actual representatives of the Weil plane
for K'. This also puts A into the scope of the recorded
discriminant-one theorem on its powers. For clarity, the following
explicit GST source transfer only needs the Weil-plane part of that
external theorem.

## 3. Native field switch by actual quaternionic graph waves

Over C write H^1(A,C)=U tensor M with dim U=2, dim M=4, and D_C
acting on U. The two Weil lines for any embedded K are

    (ell_+)^(tensor 4) tensor det(M),
    (ell_-)^(tensor 4) tensor det(M),

inside Sym^4(U) tensor det(M) in wedge^4(U tensor M), where ell_±
are the two K-eigenlines of U. This inclusion can be seen directly
by mapping the pure fourth power of u to the wedge of u tensor a
basis of M; polarization of that map gives the indicated Sym^4
copy. It is injective (in a basis of U the five distinct weights
have nonzero expansions).

The rational algebraic cycle-class span in H^4(A,Q) is invariant under
D^*: a rational quaternion endomorphism becomes an actual isogeny
after clearing its denominator; its pullback on H^4 differs by a
nonzero rational fourth power. Thus the complexified span is a
Zariski-closed linear subspace invariant under D^*(Q), which is
Zariski dense in D_C^*=GL_2(C) because D is a rational affine
four-space and invertibility is a nonempty Zariski-open condition.
The same span is therefore invariant under GL_2(C).

It contains a pure fourth-power line from the actual K' source.
The GL_2 orbit of that line spans Sym^4(U) tensor det(M): in a basis
e,f, use (e+t f)^4 for five distinct t and the Vandermonde determinant
with nonzero binomial factors. This includes the two Weil lines for
the originally prescribed K. Rational rank/descent now supplies
actual rational cycles representing the entire original Weil plane.
No isogeny between varieties of distinct discriminant was postulated.
All graph letters act on the same original A.

Equivalently, a finite subset of the actual D^*(Q) graph orbits spans
the five-dimensional Sym^4 sector: the real/complex density argument
is only a proof of finite span, not an infinite sum in Chow.
The original CM two-eigenvalue GST wave and mixed ambient seed can
be used for the original K chart once the source is obtained.

## 4. Upgrade to simple Weil fourfolds with an anti-K map

Let A be SIMPLE of dimension 4 and Weil type for K, with
E=End^0(A) a division algebra, and assume some nonzero rational
endomorphism t satisfies ta=bar(a)t for all a in K. The anti-K
space M is stable under Rosati. If it contains any nonzero symmetric
element, that element is invertible by simplicity; apply the
divisor-source construction in gst-native-tensor-dfold-source.md
section 6a. This produces both original Weil classes outright.

In the remaining case every anti-K element is skew (its symmetric
part would be anti-K and zero). Fix nonzero t in M, and let C be
the centralizer of K. Then M=t C and every element of E decomposes
as its K-linear and anti-K parts: conjugation by any generator i
with i^2 rational negative is an involution with those eigenspaces.
Therefore E=C direct sum t C.

For c in C, tc is skew, so c^dagger=t c t^(-1); since the left side
reverses multiplication and the right side preserves it, C is a
commutative field. This nontrivial involution on C restricts to
conjugation on K; let F be its fixed field. It is totally real:
a Rosati-self-adjoint operator is self-adjoint in the positive
polarization/Hodge metric on H_1(A,R), hence its eigenvalues are
real, and every embedding of F occurs on its nonzero F-module.
C/F has degree two. Also t^2 is in F and is totally negative,
since t^dagger t=-t^2 is positive definite. Thus E is a totally
definite quaternion algebra over F (over every real embedding,
C is complex and t^2<0), with its canonical conjugation as Rosati.
In particular dim_Q E=4[F:Q] divides 8, the dimension of V.

If [F:Q]=2 then V has rank one over E. This is actually impossible
for a simple A with exactly this E. Use the same skew-hermitian
description, now with the reduced trace to F followed by field
trace to Q. In a right E-basis the polarization is represented by
a nonzero pure q in E. The real Hodge complex structure J commutes
the right action of E, so it is left multiplication by j at each
real embedding (E_R is a product of Hamilton algebras). Since
j^2=-1, bar(j)=-j, and preservation of the polarization gives
bar(j) q j=q (use the trace pairing and right E-linearity of J).
It follows that jq=qj. The rational left multiplication by q thus
commutes J, so is a rational Hodge endomorphism of H_1(A,Q).
Such an endomorphism comes from End^0(A): after clearing a
denominator it preserves the lattice and is a holomorphic map of
complex tori, hence algebraic for an abelian variety. But left
multiplication by q is not in the right E action, since equality
would imply q commutes with every element of E, contrary to q
being a nonzero pure quaternion. Contradiction.

Consequently F=Q in the remaining skew case. Section 1--3 now
applies to this actual definite quaternion algebra. We have proved:

    Every simple Weil-type abelian fourfold admitting a nonzero
    anti-K rational endomorphism has algebraic original Weil classes,

using either the direct GST divisor birth or the actual new
discriminant-field switch with the recorded discriminant-one result.
The dimension argument is specific to fourfolds.

## 5. Further simple fourfold case: a quartic subfield containing K

An independent geometric source exists when E of a simple Weil
fourfold contains a commutative field L of degree 4 over Q containing K.
The rational H^1 is rank two over L (with pullback convention).
Each of the four L-eigenspaces V_sigma over a Galois splitting field
has dimension two. Among the two embeddings extending each K-embedding,
the dimensions of the (1,0) parts add to two by Weil type.

If any L-eigenspace were entirely (1,0) or (0,1), the other one over
that K-embedding would be entirely the opposite type. Complex
conjugation gives the same property over the conjugate K-embedding.
Thus all four eigenspaces would have pure single Hodge type.
Every L-linear endomorphism of H^1_Q would then be a Hodge
endomorphism; its algebra M_2(L) contains nontrivial idempotents.
By the same full faithfulness for abelian varieties this contradicts
simplicity. Therefore each L-eigenspace has Hodge dimensions (1,1)
in degree one (one vector of type (1,0) and one of type (0,1)).

Each top wedge^2 V_sigma has Hodge type (1,1).
The sum of these four one-dimensional eigenspace wedges is Galois
stable, hence is the base extension of a rational Hodge subspace of
H^2(A,Q). By Lefschetz (1,1) it consists of actual divisor classes
after extension of coefficients. The product of the two wedge lines
over the given K-embedding is its nonzero top Weil wedge in degree
four. Rational descent yields actual representatives of both
original Weil classes. Here no discriminant-one theorem is needed.

In particular this covers E a quartic field containing K.
If K is central in E and E is noncommutative then dim_Q E divides 8,
so E must be degree-two central division algebra over K. Its
Rosati involution on K is conjugation. It has a noncentral symmetric
element s: otherwise all symmetric elements would be central and
multiplication of any skew element by central imaginary i would
also be symmetric, forcing the entire E to be central. Then K(s)
is a commutative degree-four subfield (a noncentral element of a
quaternion division algebra has quadratic minimal polynomial over
the center). Apply the preceding result.

These scoped sources remove additional endomorphism loci, including
simple cases, not just special products. They leave the fundamental
case E=K and possibly degree-eight commutative fields without a
quartic intermediate field. They do not establish universal source
existence for all varieties.

## 6. CM polarization switch: no change of imaginary field needed

There is an independent way to change the discriminant of a Weil-type
CM variety, including the simple fourfolds with a degree-eight
commutative endomorphism field and no quartic intermediate field.
It uses only an actual rational change of polarization on the SAME A.

Let A have dimension m=2p and a full CM endomorphism field E of degree
2m, containing the prescribed imaginary quadratic K. Assume A is of
Weil type relative to K, with Rosati conjugation on K. The involution
on E fixes a totally real field F of degree m: it is nontrivial on K,
and self-adjoint elements have only real eigenvalues in the faithful
E-module H_1. E=KF and E has no real embeddings. The rational H_1 is
rank one over E; identify it with E. By the trace pairing the
polarization has the form

    psi(x,y)=Tr_(E/Q)(xi bar(x) y),        bar(xi)=-xi.

Indeed psi(x,y)=psi(1,bar(x)y) by the Rosati identity and the trace
pairing represents the functional on the right. Write xi=i c for a
nonzero pure i in K and c in F. The associated K-hermitian form is

    H_c(x,y)=Tr_(E/K)(c bar(x)y).

On any K-basis consisting of a Q-basis of F its entries are
Tr_(F/Q)(c b_i b_j). Its signature is (p,p) by the polarization
and Weil type, so exactly p real embeddings of c are positive
and p negative. Equivalently the signature follows by diagonalizing
the trace form via the embedding matrix.

Choose a real primitive element a in F with its m distinct real
embeddings a_1<...<a_m ordered so that the sign of c at the i-th
embedding is (-1)^(m-i). This ordering is attainable: F is dense
in R^m under the simultaneous real embeddings because it is the
image of Q^m by an invertible real linear map. The desired strict
inequalities describe a nonempty open set. Distinct embeddings
also prove that a is primitive. Let P(T) be its monic minimal
polynomial, degree m. Then

    P'(a_i)=product_(j!=i)(a_i-a_j)

has exactly the indicated alternating signs. Set

    c_new = 1/P'(a),       f = c_new/c.

The element f in F is totally positive. Changing the polarization
by the actual Rosati-symmetric rational endomorphism f gives a
positive Riemann form; a positive integer multiple makes it
integral, hence an actual polarization on A. The original K action
is unchanged and still satisfies the same Rosati compatibility.
It is essential that the signs were matched; an arbitrary change
of determinant without ampleness would not prove this.

The new K-hermitian form has the following exact determinant in the
K-basis 1,a,...,a^(m-1):

    B_rs = Tr_(F/Q)(a^(r+s)/P'(a))
          = sum_i a_i^(r+s)/P'(a_i),      0<=r,s<m.

By Lagrange interpolation, for 0<=k<m,
sum_i a_i^k/P'(a_i) equals the coefficient of T^(m-1) in T^k,
i.e. 0 for k<m-1 and 1 for k=m-1. Thus B is anti-triangular
with ones on its antidiagonal. Its determinant is
(-1)^(m(m-1)/2)=(-1)^p. In the signed Weil convention the
discriminant is exactly 1. Multiplying the polarization by an
integer m_0 multiplies the determinant by m_0^(2p), a norm from
K, so the conclusion survives integrality.

**Theorem:** any Weil-type full-CM abelian fourfold can be given
a discriminant-one polarization for its original K. More
generally this discriminant normalization is valid in every even
dimension, but the prior geometric algebraicity theorem we invoke
is specifically the fourfold one. By that theorem the original
Weil classes on the original CM fourfold are actual algebraic
classes, independently of the discriminant of its originally
supplied polarization. There is no isogeny to a hypothetical
different variety and no choice of preimage of the desired class.

This inverse-derivative construction is not merely a symbolic
determinant manipulation: total positivity is checked through
the simultaneous real ordering, and actual ample polarization
is derived from the original positive Riemann form.

### 6a. Exact nontrivial-discriminant test

Take the arithmetic model F=Q(sqrt(2),sqrt(3)), a=sqrt(2)+sqrt(3),
P(T)=T^4-10T^2+1, K=Q(i), c=P'(a)(a+5).
All real embeddings of a+5 are positive. Thus c has the required
two positive and two negative signs. Its trace determinant has class

    Norm_F(a+5)=P(-5)=376=2^3 47

modulo K-norms (the squared polynomial discriminant is a norm).
This class is nontrivial because 47=3 mod 4 occurs to odd exponent.
The new c'=1/P'(a) has f=1/(P'(a)^2(a+5)) totally positive.
Wolfram returns exactly

    Tr(a^(r+s)/P'(a)) = [[0,0,0,1],[0,0,1,0],
                          [0,1,0,10],[1,0,10,0]], det=1.

It also gives discriminant P=147456 and Norm(a+5)=376. This is
a concrete exact arithmetic example of changing a nontrivial norm
class to the trivial one while retaining all polarization signs.
It is not a claim that this numerical field/model is a simple
abelian variety, nor a computational proof of algebraicity.

## 7. Exhaustion of extra endomorphism cases for SIMPLE Weil fourfolds

Combine sections 4--6. For simple A, E=End^0(A) is a division
algebra, and its rational dimension divides dim_Q H_1=8 by
the E-module structure. It contains the specified K, so possible
dimensions are 2,4,8.

* If there is a nonzero anti-K element, section 4 applies.
* Otherwise conjugation by a pure K generator decomposes E into
  centralizer and anti-centralizer, the latter zero; thus K is
  central in E. If E is a field of degree 4, use section 5.
* If E is noncommutative with K central, its dimension must be 8
  (a central division algebra has square dimension over its center,
  which contains K). Its noncentral symmetric element yields the
  degree-four subfield used in section 5.
* If E is a commutative field of degree 8, section 6 applies.

Therefore every simple Weil fourfold with End^0(A) STRICTLY
LARGER THAN K has its entire original exceptional Weil plane
algebraic, by explicit actual divisor birth or one of the two
discriminant switches plus the previously recorded external
source theorem. In some of the division-algebra cases a resulting
divisor source may itself imply a larger endomorphism algebra
than the putative one; that only makes the case empty, not a
failure of the implication. We are not asserting all these
hypothetical endomorphism structures actually occur.

The most generic simple Weil case End^0(A)=K is not covered by this
argument: its Rosati-fixed rational endomorphism subspace is Q,
so all rational polarizations are proportional, and scaling
changes the determinant only by a norm. There is no alternative
embedded K or extra pure field element on which to apply either
field switch. This is a precise remaining locus, not a claim
that its Weil classes are nonalgebraic.

A further route would be actual semiregular deformation of a
returned source from one of the extra-endomorphism points into
a fixed nontrivial-discriminant K-family. The Weil cohomology
class remains Hodge, but persistence of algebraic cycles does not
follow from Hodge-type persistence. A CM locus is countable, so
its source membership alone does not meet the earlier uncountable
cardinal-spreading criterion. In particular no unbounded-degree
collection of CM examples is silently converted into a dominant
Hilbert family. This is the next real geometric condition for
the generic chart; even a full Weil result would not yet cover X
outside the abelian-fourfold family.

## 8. Nonsimple Weil fourfolds: actual split and block sources

The same methods also cover the decomposable locus. This argument
does not presume all Hodge classes on powers of arbitrary lower
dimensional abelian varieties.

First suppose A has a nontrivial K-stable abelian subvariety B.
Its orthogonal complement C for the polarization is K-stable by
Rosati conjugation, and B x C -> A is a K-linear isogeny.
The rational polarization splits on this product. Actual cycle
representatives can be transferred along the isogeny by proper
pushforward divided by its degree, since pullback and pushforward
satisfy the projection formula.

If an odd-dimensional K-stable factor occurs, let r=dim B be odd.
Scale its rational polarization by a positive rational number f,
leaving the complementary factor fixed. This changes the signed
Weil discriminant of A by f^r. Its original signed determinant
delta_0 is positive (signature (2,2)). Choose a positive rational
representative delta_0 and f=delta_0. Then the new determinant
class is delta_0^(r+1), a rational square, hence a K-norm.
This is an actual rational ample polarization on B x C and
transports to one on A by the rational inverse isogeny; clear
denominators. The discriminant-one source theorem now applies to
this same A and same K.

Otherwise the proper K-stable split is into two abelian surfaces.
If both K-signatures are (1,1), the two top K-eigenline wedges in
H^2 of each surface are Hodge (1,1), and their direct sum is a
rational Hodge subspace. Actual divisor classes give these wedges
after coefficient extension. Their external products are exactly
the two Weil lines for A, and rational descent plus the isogeny
returns actual original-A representatives. If one surface has
signature (2,0) or (0,2), its H^1 K-eigenspaces are each of pure
Hodge type. Every K-linear endomorphism of its rank-two K-module
is a Hodge endomorphism, hence algebraic on the surface. A
K-rank-one rational idempotent yields a K-stable elliptic factor
(up to isogeny), reducing to the odd-dimensional case.

It remains to handle nonsimple A with NO proper K-stable factor.
Let E=End^0(A), C the centralizer of K. Absence of a K-stable proper
factor says C has no nontrivial idempotent (a rational idempotent
can be cleared and its image gives an abelian subvariety).
The Rosati involution preserves C. Its Jacobson radical, if nonzero,
is stable under involution; for a nonzero x in it, x^dagger x is
positive semidefinite nonzero and hence not nilpotent on H_1(A,R),
contradicting nilpotence of the radical. Thus C is semisimple and
with no nontrivial idempotents it is a division algebra. Since A
is nonsimple, E is not a division algebra and C!=E.

Conjugation by a pure K generator gives the direct decomposition
E=C direct sum M of commuting and anti-K maps. Here M is nonzero.
Every nonzero t in M is invertible: t^dagger t is a nonzero member
of the division C and hence invertible, giving a left inverse
for t in the finite-dimensional E. If some such t is symmetric,
the actual divisor-source argument in the tensor D-fold note
section 6a proves both original Weil classes algebraic.

If all of M were skew, M=tC and precisely the calculation of
section 4 would make C a field with nontrivial positive involution,
E a totally definite quaternion algebra over its fixed totally
real field F. Such a quaternion algebra is division (already its
scalar extension at any real embedding is Hamilton division, so
it cannot be the split matrix algebra over F). This contradicts
nonsimplicity of A. Therefore a nonzero symmetric, invertible
anti-K map does exist, completing the divisor-source construction.

Combining sections 1--8: **for every Weil-type abelian fourfold,
the original Weil classes are algebraic if A is nonsimple OR
End^0(A) strictly contains K.** This result uses the established
discriminant-one theorem only on a polarization/field proved to
have discriminant 1; other cases use actual divisors. The
remaining simple minimal-endomorphism case End^0(A)=K with
nontrivial fixed discriminant is not supplied. The general GST
hypothesis for arbitrary projective X is still strictly broader.

## 9. A sharp limit of polarization switching on minimal-End powers

Let A be simple of Weil type with E=End^0(A)=K and original
nontrivial discriminant delta. On A^k, End^0=M_k(K).
An embedding of a DIFFERENT imaginary quadratic field L into
M_k(K) would make K^k a module over the compositum KL (the
tensor product K tensor_Q L is a field of degree two over K).
Thus k must be even. No odd power admits this particular
different-field switch.

An embedding of the abstract original K in M_k(K) diagonalizes
over K with multiplicities r,s, r+s=k, for the identity and
conjugate characters. This holds also if it is not the central
diagonal embedding. A compatible polarization is represented
relative to the product polarization by a positive Hermitian
matrix on K^k; Rosati conjugation for this new embedding forces
the two multiplicity blocks to be orthogonal. Its induced
Weil Hermitian determinant on each block is the original
four-dimensional determinant to the block multiplicity, times
the fourth power of the coefficient Hermitian determinant.
Conjugating the K action on a block changes the original
Hermitian form by conjugation and the sign of its chosen imaginary
trace factor; its four-dimensional determinant class is unchanged.
Consequently the total signed discriminant has class delta^k
(all fourth-power determinant factors are norms, and the signed
convention is + in dimension 4k).

Relative to the original Weil plane on A, the full plus determinant
for this action has signed tensor address r-s, same parity as k.
Thus on odd powers this action cannot normalize a nontrivial
delta by polarization; on even powers the determinant can be
trivial but the address is even. This does not exclude other
actual algebraic tensors of odd weight on A^k. It rules out
the tempting conclusion that simply increasing the number of
isotypic copies and renaming the imaginary field suffices.

The genuine open continuation for this chart is an odd and
coprime source via actual higher-power geometry, or deformation
with an actual returned cycle, not more of the field-switch
operations whose limits are computed here.

## 10. Proof and computation receipts

The new central mathematical moves are (1), the field selection
K'=Q(q_1 q_2), finite actual graph transfer, and the inverse-derivative
CM polarization. These use quaternion
linear algebra, Rosati and the earlier branch-authenticated theorem
only at discriminant 1. The remaining restricted sources in sections
4--5 use the full faithfulness of H_1 for complex abelian varieties,
which follows from the analytic lattice description and algebraicity
of holomorphic homomorphisms of projective abelian varieties.

The exact Wolfram check gst-quaternionic-discriminant-check.wl
verifies the symbolic two-by-two determinant, multiplicativity
of the reduced norm in explicit quaternion coordinates, and a
five-vector orbit determinant, plus the inverse-derivative quartic trace
form determinant. All six exact checks returned True. The arithmetic
theorem `GSTWeilSeedDiscriminator.inverseDerivativeTraceDet` also passed
the pinned Lean 4.33.0-rc2 locally, with axiom receipt only
propext, Classical.choice, Quot.sound. It is evidence for the algebraic
calculations, not a Lean formalization of the geometric theorem
or a proof of the external Floccari--Fu theorem.
