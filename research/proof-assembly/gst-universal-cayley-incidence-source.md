# W01/W07/W09 — Universal Cayley incidence, exact source return and smoothing test

Base d3659b401388ce39b5792e6517d8a661161d5d29.
Target unchanged: the unrestricted original-X primitive source, followed by
the strict compiler and GSTHodgeProofSpine.closeFamily. This is a new
arbitrary-X incidence construction. No smoothness of its total hypersurface
is presumed; in particular ordinary homology is not silently identified
with intersection homology.

## 1. An explicit hypersurface containing a copy of every original X

Let X be smooth connected projective, embedded in B=P^N, codimension c>=2
(enlarge N if needed). Choose d large enough that I_X(d) is generated
by global sections, and a finite generating list s_1,...,s_r, r>=c.
Repetitions or zero sections may be appended, so r may be arbitrarily
large. The common zero SCHEME is X. Write L=O_B(d), l=c_1(L).

In B x P^(r-1) define the actual hypersurface

    H = { sum_i y_i s_i(x) = 0 }.

It has bidegree (d,1), complex dimension D=N+r-2. Write f:H->B,
xi=c_1(O_P(1)) restricted to H, U=B\X, F=X x P^(r-1).
Over U it is the projectivization of the kernel bundle of the
surjection O_U^r -> L|U, hence has projective fibers P^(r-2).
Over X its fiber is the whole P^(r-1). H is integral: its open
projective-bundle part is integral and dense, since F has codimension
c-1>=1 in the pure-dimensional Cartier hypersurface; the equation is
generically reduced and the Cartier hypersurface is Cohen–Macaulay.

Because the generators generate the ideal sheaf, their differentials
give a surjection O_X^r -> (I_X/I_X^2) tensor L. Its kernel is a vector
bundle K_X of rank r-c. In the coefficient lines convention,

    Sing(H) = P_X(K_X).

If r=c this is empty. If r>c, its dimension is n+r-c-1,
where n=dim X. At a singular point take analytic normal coordinates
z_1,...,z_c for X. Express the generators as s_i=sum_j a_ij z_j.
Some c-by-c minor of the coefficient matrix is invertible on a
neighborhood of the point. Changing the homogeneous coordinates y
by the resulting invertible matrix over this neighborhood gives

    sum_(j=1)^c z_j y'_j = 0.

At a singular point some y'_i with i>c is nonzero. On this projective
affine chart the equation is precisely sum z_j u_j=0, independently
of the coordinates along X and the remaining projective directions.
Thus H has transverse ordinary quadratic singularities of dimension
2c-1 along a smooth projective-bundle locus. This local normal form
is global along the base in the sense that no extra singularities
occur. It is not an isolated node assertion.

H is rational, since over the generic point of B it is a projective
space. Rationality alone does not imply Hodge algebraicity of this
singular H, as the exact return below makes clear.

## 2. Homological splitting with explicit geometric maps

Use rational Borel–Moore homology (for projective spaces this equals
ordinary homology). Put P=P^(r-1). Denote by i:H->B x P and j:F->H
the inclusions, by b:X->B the embedding. For k arbitrary define

    a_t : H_(k-2t)(B) -> H_k(H),  0<=t<=r-2,

by taking the external product with the fundamental class of P,
capping with xi^(r-2-t), and then the refined divisor intersection
i^! for the equation of H. These are geometric maps: the refined
intersection here is the localized Euler class of the line bundle
L box O_P(1), acting on Borel–Moore homology. It is defined also
when the zero divisor is singular, via the Thom class of the zero
section of the line bundle and pullback by its defining section.
It is compatible with proper push, cap products, localization long
exact sequences, and the usual cycle-class map for refined Cartier
intersection. No Poincare duality on H is needed.

Define the top-fiber injection candidate

    b_top : H_(k-2(r-1))(X) -> H_k(H),
    w |-> j_*(w x [P]).

We claim the direct-sum map A=(a_0,...,a_(r-2),b_top) is an isomorphism.
This is an additive homological claim, not multiplication of Chow rings.

### 2a. Triangular retraction of the base terms

For u=0,...,r-2 put Phi_u(v)=f_*(xi^u cap v).
The projection formula for the divisor class l+xi gives

    Phi_u a_t(w) =
        w                if u=t,
        l cap w          if u=t+1,
        0                otherwise.                      (1)

Indeed the external product with P contributes only from total
projective-power r-1, after the cap by (l+xi)xi^(r-2-t+u).
Thus the matrix Phi a is triangular with identity diagonal and a
single shifted l-cap term. It has an explicit finite inverse (the
alternating finite geometric series for the nilpotent shift).
The map Phi b_top is zero since u<r-1 and the projective-factor
homology after capping has positive degree. In particular all
base terms inject independently of b_top. This also works after
restricting to U, where a_t becomes exactly the projective-bundle
homology basis: it is the refined restriction of a product cycle
to the smooth P^(r-2) bundle, then capped by its relative power.

### 2b. Boundary calculation proving top-fiber injectivity

For F write v_t(w)=w x [P^t], inside Borel–Moore homology of F,
for w in H_(k-2t)(X), 0<=t<=r-1. These form its ordinary direct
projective-bundle decomposition. The localization connecting map
for the closed/open pair (H,F) has image

    im(partial_H) =
      sum_{t=0}^{r-2} { v_t(w)+v_(t+1)(l cap w):
                      w in im(partial_B)
                        subset H_(k-2t)(X) },              (2)

where partial_B is the localization boundary for (B,X) in the
corresponding degree. To check (2), every class in
H_(k+1)^BM(H\F) is a sum of its projective-bundle generators
a_t^U(z), with z in H_(k+1-2t)^BM(U). Naturality of the localized
Euler class and external product with P under localization gives
its boundary as the same refined intersection over X applied to
partial_B z. Over X the defining section vanishes identically.
The localized first Chern class is therefore the ordinary
c_1(L box O(1)) acting on the restriction (the Thom class pulled
back by the zero section). Capping by (l+xi)xi^(r-2-t) is exactly
v_t(w)+v_(t+1)(l cap w). Conversely all such w have a boundary
preimage by definition, so every stated summand occurs.

No nonzero pure v_(r-1)(w) belongs to (2): the coefficient in
fiber degree 0 forces the first input w_0=0, that in degree 1
then forces w_1=0, and inductively every input is zero. This
uses the direct-sum projective-bundle decomposition of F, not
a dimension count on the singular H. Localization exactness
therefore proves b_top injective.

### 2c. Surjectivity and cancellation of lower fiber terms

For v in H_k(H), use its restriction to H\F. By the projective
bundle formula this restriction is a sum of a_t^U(z_t).
It is not necessary that the z_t lift to B individually:
apply Phi to v and use (1) over U to see that
z=(Phi a)^(-1) Phi(v)|U, so they DO lift to classes on B.
Subtract the corresponding base classes; the remainder pushes
from F by localization.

For all w in H_(k-2t)(X), the same zero-section calculation
and proper-push compatibility give the relation

    j_* v_t(w) =
        a_t(b_*w) - j_* v_(t+1)(l cap w),  t<=r-2.         (3)

This removes each lower fiber term in order, leaving only
b_top plus base classes. Thus A is surjective and (1),(2)
prove its injectivity.

We have the exact splitting

    H_k(H,Q) =
      direct_sum_(t=0)^(r-2) H_(k-2t)(B,Q)(t)
        + H_(k-2(r-1))(X,Q)(r-1).                         (4)

Here (t) accounts for the Tate weight of a homological projective
t-fold; it is not a cohomological grading shift. All maps preserve
the indicated rational mixed Hodge structures (proper push,
external product, and refined algebraic divisor intersection
with its Tate twist). In particular all ordinary homology of H
is pure, despite its singular locus. For B=P^N the first summands
are Tate in even degree and zero in odd degree.

## 3. Exact Chow source existence equivalence, not just homology

The same maps a_t and b_top on algebraic cycles are actual rational
Chow operations. In degree q of complex cycle DIMENSION, they give
a surjection

    sum_(t=0)^(r-2) CH_(q-t)(B)_Q
       + CH_(q-r+1)(X)_Q -> CH_q(H)_Q.                    (5)

Indeed restrict a cycle to the projective bundle over U, express
it in that projective-bundle basis, lift its coefficients to B
by Chow localization, and subtract the corresponding a_t.
The remainder comes from F; apply (3) in Chow, where it follows
from refined Cartier self-intersection and proper push. No
injectivity of (5) in Chow is required or claimed.

Under the isomorphism (4), every base summand is spanned by actual
cycles (B is projective space). The entire cycle-class image in the
top-fiber summand is EXACTLY b_top of the cycle-class image on X:
one direction follows from the actual operation b_top; the
reverse follows from (5) and the uniqueness in (4).

Consequently, writing Def_q(V) for rational Tate homology classes
in H_(2q)(V,Q) modulo actual q-dimensional cycle classes,

    Def_q(H) ~= Def_(q-r+1)(X)(r-1).                      (6)

The twist here expresses the homological grading; both sides
are equal as rational defect vector spaces after the shift.

There is also a precise ambient-kernel identity for every k:

    ker(i_*:H_k(H)->H_k(B x P))
      = b_top(ker(b_*:H_(k-2(r-1))(X)->H_(k-2(r-1))(B))).

Indeed i_*v=0 implies Phi(v)=0 by cap products and projection
to B. By (1) and (4) v must be a pure top-fiber class.
Its ambient push is b_*w x [P], proving the equality.
For even degree k=2q with 0<=q-r+1<=dim X, the ambient
map b_* on this homology is onto the rank-one projective
space generator (test an actual linear section of X).
The kernel dimension is exactly b_(2q-2r+2)(X)-1.
For odd k the entire shifted odd homology of X lies in the
ambient kernel. No unexplained extra channels occur.

This is a genuine source equivalence for an explicit equation
linear in auxiliary coordinates, on products of two projective
spaces. A cycle on H representing the lifted marked class
returns via (5) and (4) to an actual cycle on original X.
In particular no standard-conjecture inverse, no arbitrary
cohomological Hodge projector and no presumed Chow source of
the target is used to prove the equivalence. It does not show
that the defect in (6) is zero.

## 4. Why a smooth deformation of this equation cannot solve source birth

Let n=2p and q=p+r-1. A primitive middle class alpha on X
has Poincare-dual homology gamma in H_(2p)(X,Q). By (4) its
lift b_top(gamma) is nonzero. Its push to the smooth ambient
B x P is b_*gamma x [P], which is ZERO: H_(2p)(B) has only
the linear p-plane generator, and its coefficient is the
H^p-period of gamma, zero by primitivity. Thus every nonzero
primitive middle direction of X gives an explicit new
ambient-null class on this rational singular hypersurface.

If r>c, then

    2q - dim_C H = 2(p+r-1)-(N+r-2) = r-c > 0.

A smooth hypersurface H' of the same bidegree exists: (d,1)
is very ample, so use Bertini. Its homology in degree 2q is
entirely inherited from the ambient in the following precise
sense. By Poincare duality on H', H_(2q)(H') is identified with
H^(2D-2q)(H'), and 2D-2q<D. Weak Lefschetz makes this latter
group the restriction from B x P. The ambient proper push
on H_(2q)(H') is injective: its dual restriction on
H^(2q)(B x P) is surjective by hard Lefschetz on H' and
the already proved below-middle restriction surjectivity.
Equivalently the high-degree cohomology is obtained by
multiplication of inherited lower-degree classes by powers
of the inherited ample class.

For any one-parameter smoothing inside the fixed ambient,
homological specialization to H commutes with the push to
B x P (use nearby cycles, or the specialization map of a
proper topological family). Thus a nonzero ambient-null
b_top(gamma) cannot be the specialization of a class on H':
if it were, that class would have zero ambient push, and
the injectivity just proved forces it to be zero.

This is stronger than saying a smoothed cycle may fail to
remain Hodge. The required inherited primitive homology
direction itself cannot come from the smooth member at all.
The argument applies to every original variety, not just a
fixture. If r=c the excess disappears; H itself is smooth,
but the condition that the ideal of X be generated by c
global equations is the complete-intersection assumption
and is not available for arbitrary embeddings.

## 5. Precise next possible source mechanism

The universal target is now equivalent to vanishing of the
defect (6) in the top-fiber summand for this very explicit
class of rational singular hypersurfaces. Their singular
locus is a projective bundle over X, and replacing its
cohomology by known Tate classes would simply assume the
same source problem. The Chow and homology computation
shows exactly which classes lie in the top-fiber summand,
so the ordinary projective-bundle recipe, ambient linear
cuts and smooth deformations supply no new primitive source.
A genuinely new geometric mechanism would have to construct
a cycle specifically in this ambient-null summand.

Evidence: mathematical derivation (self-reviewed), using
Borel–Moore localization, refined Cartier intersection,
projective-bundle formulas, weak/hard Lefschetz and actual
proper pushes. No new Lean kernel proof or universal
source-existence conclusion is asserted.

## 6. Uniform N+1 generators and the EXACT smoothing cokernel

The preceding construction admits a uniform choice of r=N+1, no
matter how complicated the initial ideal of X is. Start with the
full generating space H^0(B,I_X(d)), and take N+1 general members.
Off X, the common-zero incidence imposes N+1 independent value
conditions at each point, and the point has dimension N, so
a general tuple has no common zero off X. Along X their normal
derivatives are a general tuple of N+1 values in each fiber of
the rank-c conormal twist. The rank-<c condition on a c by (N+1)
matrix has codimension N+2-c=n+2>n. The derivative evaluation
is surjective at each fixed point because I_X(d) is generated.
The incidence over X therefore cannot dominate the tuple space.
A general tuple generates the conormal everywhere on X, hence
generates I_X locally by Nakayama. These two open conditions
give the same scheme X as the zero locus of exactly N+1 sections.

Take this choice, n=2p, N=n+c, and set q=p+N as in section 4.
Now D=2N-1, and the only nonzero base terms in (4) in degree
2q are t=p,...,N-1, each of dimension one. Indeed q-t must
lie in [0,N]. They give p+c=N-p independent Tate lines.

Consider a smoothing to H' inside B x P^N. By weak Lefschetz
and duality its H_(2q) is inherited from ambient cohomology
in degree 2(D-q)=2(p+c-1), with dimension p+c. Its homology
is spanned by the actual refined intersections with ambient
product linear spaces of dimension q+1: those ambient
homology generators are w_t x [P^(t+1)], for t=p,...,N-1,
w_t the linear (q-t)-plane class in B. Their intersection
with the smooth hypersurface is an actual Chow class and
specializes to a_t(w_t) by refined-intersection compatibility
in the family. (The corresponding cohomology classes on H'
are just the restrictions of the ambient degree-2(D-q)
classes, by smooth Poincare duality.) Thus the image of
homological specialization is EXACTLY the base summand
of (4), not merely a subspace containing some ambient cycles.

In particular we have the sharp split quotient

    coker(H_(2q)(H') -> H_(2q)(H))
        ~= H_(2p)(X)(N).                                 (7)

The specialization is injective in this degree, as proved
in section 4. The quotient's entire Tate defect is exactly
that of X, and its ambient-null part has dimension
b_(2p)(X)-1. There is one remaining ambient degree line
in the quotient, itself algebraic on H via a linear section
of X times P^N. This last line is not a hidden primitive
source.

This gives a uniform geometric description of ALL new middle
homology from an arbitrary X appearing in a single rational
hypersurface degeneration. It also determines the specific
cycle problem on the degeneration: finding cycles in this
new top-fiber summand, not transporting any combination of
the smooth ambient classes.

Exact independent Wolfram receipt: gst-cayley-incidence-check.wl
computes the base column rank, the rank after adding the top
ambient image line, and equality of the smooth specialization
columns with the base columns, for p=1,...,8 and c=2,...,8.
The kernel returned {56,56,{}} (all 56 parameter pairs passed).
The arbitrary-parameter proof is section 6; this is a finite
rank check of its grading and ambient intersection conventions.
