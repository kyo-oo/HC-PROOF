# Connected, degree-balanced primitive native sources on the original X

Base: 682be0fcc4a815eb930b34ffc3600d81df7fa4d0.
This strengthens the actual source geometry in
smooth-determinantal-nodal-completion.md. It starts from an algebraic
primitive class, not from a Hodge class of unproved algebraicity.

## 1. Connectedness for high twists of a fixed bundle

Let X be smooth connected projective of dimension n, H very ample,
1<=p<n<=2p+1, and B an algebraic bundle of rank R>=p.
Put k=R-p+1. For sufficiently large t, B(t) is generated. For a
general map phi: O_X^k -> B(t), its maximal-minor degeneracy scheme Z
is smooth of pure codimension p (if nonempty). This is the existing
rank-stratum argument: the next rank stratum has codimension 2(p+1)>n.
In fact Z is nonempty for high t since its class is c_p(B(t)),
whose degree against H^(n-p) has leading term
binom(R,p)t^p deg_H(X)>0.

**Claim:** for every sufficiently large t a general Z is connected,
and therefore integral.

At expected grade p the Eagon–Northcott complex resolves O_Z.
Its term in homological degree j, 1<=j<=p, is

    C_j = wedge^(k+j-1)(B(t)^*) tensor Sym^(j-1)(O_X^k)
              tensor det(O_X^k).

(The last two factors are trivial bundles; a dual convention for
the trivial factors makes no difference to the argument.)
In particular C_j is a direct sum of copies of
wedge^(k+j-1) B^* twisted by -(k+j-1)tH.
For k=1 this is simply the Koszul resolution.

Serre duality and Serre vanishing imply uniformly over the finitely
many j that H^q(X,C_j)=0 for 0<=q<n when t is sufficiently large:
the dual cohomology in degree n-q>0 is that of a fixed bundle tensored
by K_X and a sufficiently positive twist. In the hypercohomology
spectral sequence of the resolution, C_j occupies degree -j.
Every possibly nonzero term from C_j thus has total degree n-j>=n-p>0.
The only total degree zero term is H^0(O_X)=C, with no outgoing
differential (positive column) or incoming differential (total degree
-1). Thus restriction gives

    H^0(X,O_X) -> H^0(Z,O_Z) = C

as an isomorphism. A nonempty smooth projective scheme with this
property is connected, and its irreducible components cannot intersect
because its local rings are regular domains. Hence Z is integral.

This replaces "possibly disconnected" by integral in the original
one-center theorem throughout the positive-dimensional range
p<n<=2p+1. There is no assertion of connectedness when n=p.

## 2. Equal-degree opposite sources with exact signed class

Suppose now n=2p and 0!=z is a rational algebraic primitive middle
class, H cup z=0. The earlier pure K0 construction gives an integral
virtual bundle class xi with

    ch_0(xi)=...=ch_(p-1)(xi)=0,  ch_p(xi)=M z

for a positive integer M (clear denominators of a rational Chow cycle
and use structure sheaves). Write xi=[E]-[F]. Both bundles have the
same rank. Twist BOTH by a common sufficiently high a so E(a) and F(a)
are globally generated. Choose surjections from trivial bundles
O^N -> F(a), O^N -> E(a), with the same N by adding redundant sections.
Their kernels K_F,K_E are algebraic locally free bundles. Define

    B_+ = E(a) direct sum K_F,  B_- = F(a) direct sum K_E.

Both have rank N. Increase N if necessary to N>=p. Their K classes
are N[O]+xi(a) and N[O]-xi(a). Thus all positive characters below
p vanish and ch_p(B_+)=M z, ch_p(B_-)=-M z.
Newton identities and the twist formula give

    c_p(B_+(t)) = A_t H^p + lambda z,
    c_p(B_-(t)) = A_t H^p - lambda z,
    A_t = binom(N,p)t^p, lambda=(-1)^(p-1)(p-1)! M.

Use section 1 with a common sufficiently large t for both bundles.
The resulting smooth connected integral centers Z_+,Z_- on X satisfy

    cl(Z_+) - cl(Z_-) = 2 lambda z,
    cl(Z_+) + cl(Z_-) = 2 A_t H^p,
    deg_H(Z_+) = deg_H(Z_-) = A_t deg_H(X).

The degree equality uses H cup z=0 and is exact. Their difference
has zero polarization charge and carries precisely the specified
primitive class, without any additional primitive directions.
Every positive-dimensional class in the algebraic primitive middle
subspace therefore admits such an opposite pair, not just a rational
combination of possibly singular source supports.

For any finite collection of such primitive classes, choose common
N, a, t by padding the generating systems and taking large twists.
Then all individual centers have exactly the same polarization degree.
Jointly general section parameters make distinct centers transverse
in finitely many points, with no triple intersections, by the product
evaluation and rank-stratum argument in the earlier simultaneous nodal
cut theorem. That construction provides one integral nodal cut
(p>=2) containing all centers. Along each individual Z_i, its conormal
derivative is transverse at every node on it, including crossings
(the invertible mixed Hessian identifies the tangent space of Z_i
with its conormal). Its zero set is S_i=S intersect Z_i and has length
m^p deg_H(Z_i)+O(m^(p-1)). For each Z_i the containment argument of
gst-stable-base-locus-localization.md section 4 applies unchanged:
the nef divisor (m+C_i)H-sum_{x in S_i} E_x on Bl_{S_i}Z_i forces
the restriction of EVERY section in H^0(X,I_S^(2k)(kmH)) to vanish
on Z_i, since 2|S_i|>m(m+C_i)^(p-1)deg_H(Z_i) uniformly in k.
Hence the stable-base image contains every Z_i; equality with their
union is not needed or asserted at crossings. Each paired difference
is an actual signed cycle on the cut and in its stable-base image.
In particular an
entire already algebraic primitive basis can be returned as balanced
integral source pairs with equal polarization degree.

## 3. Scope

This is a geometric realization and exact charge-matching theorem,
not a proof that arbitrary rational Hodge z has algebraic xi.
All bundle and cycle data are produced once xi has independent algebraic
origin. It neither infers native realizability from formal vector-space
rank nor replaces the existing universal GST contract. The connectedness
argument supplies the strict integral center property previously left
open in the one-center construction; equal-degree balancing is with
respect to polarization degree, not an assertion of equal Hilbert
polynomials or a new axiom for the native mass law.

Evidence: mathematical derivation, using the classical Eagon–Northcott
resolution and Serre vanishing/duality, and the existing GST pure
character, simultaneous nodal recovery and source-return theorems.
No new Lean kernel verification is claimed.
