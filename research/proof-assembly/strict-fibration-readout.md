# Strict reduced-fiber matrix units from actual fibrations

This is an independent geometry-first result for the ORIGINAL
FiniteClosedCorrespondence.transition, with no multiplicity repair.

Let X be smooth projective connected, dim X=n, m=n-p.
Let f:X -> P^m be an actual morphism and Z an integral closed
subvariety of X of dimension m. A sufficiently general linear
projection g:Z -> P^m is finite surjective: take a projective
embedding and a center disjoint from Z of the required dimension;
the induced morphism has ample pullback of O(1), hence no
positive-dimensional fiber. The case m=0 is a point.

Form K=X x_(P^m) Z as a closed subscheme of X x X. Its left
projection is the base change of g, hence finite. Let x be the
generic scheme point of an arbitrary integral m-dimensional
subvariety W of X. The original native point rule is precisely

    sum_{u in left^(-1)(x), dim closure(right(u))=m}
         [kappa(u):kappa(right(u))] [closure(right(u))].

If f(W) has dimension <m, every right image lies in
g^(-1)(f(W)), whose dimension is <m by finiteness. Hence the
strict operator is zero on [W]. The intersection number
int_W f^*(h^m) is also zero by the projection formula.

If f(W) dominates P^m, write k=kappa(P^m), L=kappa(Z),
M=kappa(W). Both L/k and M/k are finite; L/k is separable
as the ground field has characteristic zero. The scheme fiber
over x is Spec(M tensor_k L), a finite product of fields.
Every right image of such a point is the generic point of Z.
The native coefficient on [Z] is the sum of residue degrees
over L of these factors, equal to dim_L(M tensor_k L)=[M:k].
This equals int_W f^*(h^m), again by the projection formula.

Therefore on EVERY native point atom, even those over branch
loci, the unmodified, reduced-left-fiber rule satisfies

    K_nat[W] = (int_W f^*(h^m)) [Z].

The cohomological operator is

    T(alpha) = (int_X alpha cup f^*(h^m)) cl(Z).

It realizes on all point atoms and preserves the Hodge fiber,
so K is one individually realized finite closed letter of the
original GST word type. Ramification cannot interfere: a
source atom contributing to the target codimension necessarily
dominates P^m, where the finite field extension is separable.
The nonflat or ramified special fibers only occur in the
zero-contributing case. No correction terms are needed.

If actual morphisms f_j supply a spanning family of complementary
readouts on W_p^*, and actual m-dimensional sources Z_i supply
a spanning family of W_p, then Q-linear combinations of these
strict letters realize all matrix units. The full-span compiler
in GSTHodgeOrbitFrontier gives one original GST cyclic word.
These span inputs are not universal: X need not admit the
required lower-dimensional morphisms, and arbitrary Hodge
directions need not yet have algebraic source cycles.

One concrete family: products of projective spaces. Monomial
Hodge bases and their complementary monomials are algebraic.
In fact all such products already have an easier graph-only
proof: take coordinate power endomorphisms on each factor
with distinct prime degrees q_i. On H^(2p) a monomial
h_1^a1 ... h_r^ar is a pushforward eigenvector of eigenvalue
prod_i q_i^(dim P_i - a_i), which distinguishes the monomials
by unique prime factorization. The product ample seed has
nonzero coefficients in every monomial of degree p.
Thus a singleton graph suffices. The fibration lemma does not
require these factors or an endomorphism of that form.

More generally, products of pullbacks of divisor classes
from maps X -> P^1 give readouts of the required form:
take the combined map to (P^1)^m and a finite projection
from this product to P^m. Its top point pullback is a
nonzero integer multiple of the product of the degree-one
pullbacks. This is a precise additional scope, not a claim
that all divisor or primitive classes arise from such morphisms.
