# Curve-base source return for a geometric lower-degree variation

Base 0be5b98612709cfe9fba03590ee3f9c53c0a01fb.
This addresses the middle primitive source problem when the
even Tate-fiber argument does not apply. It uses an actual
relative correspondence on the varying fibers. It also gives
a counterexample to deriving that correspondence from the
Tate type of the total-space class alone.

## 1. Precise source theorem over a curve

Let X be smooth projective of dimension n=2p and
f:X->B a projective map to a smooth projective curve,
smooth over a nonempty affine open U. Let alpha in
H^(2p)(X,Q) be a rational Hodge class whose restriction
to each fiber over U is zero. Suppose rational Hodge
algebraicity in dimensions <n. Suppose there is a
smooth projective map g:Y_U->U with compactification
Y smooth projective of dimension <n, and an actual
relative algebraic correspondence C from Y_U to X_U
which induces a surjection of polarizable variations

    R^a g_* Q (-(n-1-a)/2) -> R^(n-1) f_* Q,

where 0<=a<n-1 and n-1-a is even. It suffices that
the H^1 image of this map contains the Leray
component of alpha. A global map on the VHS in this
statement is the fiber action of the actual cycle
C, not an arbitrary Hodge-linear lift.

Then alpha has an actual rational algebraic representative
on X. In particular, if Y_U is a curve family (a=1),
its compact total space is a surface, and the relevant
upstairs source is a divisor by Lefschetz (1,1).

To prove this, set c=(n-1-a)/2. An affine complex curve
has cohomological dimension one for rational local
systems. The two-column Leray sequence gives

    0 -> H^1(U,R^(n-1) f_* Q) -> H^n(X_U,Q)
      -> H^0(U,R^n f_* Q) -> 0,

and the corresponding sequence in degree a+1 for Y_U.
These maps respect the natural mixed Hodge structures
of the cohomology of the geometric variations.
Thus alpha|X_U lies in the left term and represents a
Tate type class there. A surjection of polarizable pure
variations splits as a morphism of variations (one can
take the orthogonal Hodge complement of its subvariation
kernel). Consequently on H^1 it is split surjective
as a mixed Hodge morphism. Its source contains a class
of type (p-c,p-c) and pure weight a+1=2(p-c) lifting
the Leray component. The variant using only containment
of the image is the same: split the image subvariation
and, in the mixed Hodge structures obtained on H^1,
lift the Tate class in the pure lowest-weight piece
by semisimplicity and strictness.

The injective Leray map puts the lift in the lowest
weight part of H^(a+1)(Y_U,Q). This part is the image
of H^(a+1)(Y,Q). Its rational Hodge lift on Y is
algebraic by dim Y<n. In the curve-family case the
same follows directly from Lefschetz (1,1).
Choose an actual Chow representative upstairs.

Extend C by closure in Y x_B X after choosing Y
as a smooth compactification projective over B.
Its action on H^(a+1)(Y) shifts the degree by 2c,
hence reaches H^n(X). For a relative correspondence
of degree shift 2c, its codimension in the relative
fiber product is dim(Y_U/U)+c. As an absolute
correspondence the codimension increases by one,
so its shift is still 2c. Restriction to U is
compatible with Leray, with the indicated action
on H^1 of the fiber cohomology local systems.
This follows by pullback, cup with the relative
cycle class, and proper Gysin over U. Components
over B minus U do not appear on restriction.

The returned algebraic class therefore agrees
with alpha over X_U. Its difference from alpha
is a rational Hodge class supported on the
proper closed complement. The resolved-support
lemma in gst-tate-fiber-source-descent.md
makes the difference algebraic under the
dimension hypothesis. Adding this actual
boundary cycle gives alpha on the original X.

For a pencil on an original X, blow up the
smooth base and apply this theorem to the
pulled class on the smooth total variety.
A primitive middle class restricts to zero
on every smooth ample hyperplane fiber:
Gysin after restriction equals cup by the
polarization, and Gysin in this range is
injective by dual weak Lefschetz. The proper
birational pushforward returns the cycle to
the original X. The actual relative source
correspondence, or its prescribed-image
version, is the decisive requirement.

## 2. Counterexample to deriving a niveau-one source from total Hodge type

Take X to be the smooth sextic Fermat fourfold in P^5.
It contains a plane P obtained by pairing the six
coordinates and choosing sixth roots of -1 in the
three pairs. Let h be the hyperplane class. The
class

    alpha = cl(P) - h^2/6

is rational primitive and algebraic. Its square is
21-1/6: the normal sequence on P gives c_2(N_(P/X))
from (1+h)^3/(1+6h), with coefficient
3-18+36=21, and degree(X)=6. Thus alpha is nonzero.

Take a general Lefschetz pencil of hyperplane
sections, with its smooth base locus blown up.
The middle odd cohomology of each smooth fiber D
is H^3(D), all vanishing cohomology since H^3(X)=0
by weak Lefschetz. Picard--Lefschetz irreducibility
on vanishing cohomology for the full hyperplane
system gives irreducibility over Q for a general
pencil: a general linear pencil of the complement
surjects on the fundamental group of the
complement by Zariski--Lefschetz for complements.
The fiber is a smooth sextic threefold in P^4.
By adjunction K_D=O_D(1), so H^(3,0)(D) is nonzero.
The irreducible variation R^3 therefore cannot
be the image of a nonzero polarized curve
variation twisted by (-1), whose types would
be only (2,1),(1,2). In fact no such nonzero
subvariation occurs.

The nonzero Tate Leray class nevertheless exists.
Every singular member of the general pencil has
one ordinary node disjoint from the smooth base.
Its vanishing cycle is nonzero: the cycles are
conjugate in the full discriminant system and
span the nonzero vanishing cohomology.
In the nearby-cycle sequence the map from
H^3 of the smoothing to the one-dimensional
local vanishing term is consequently onto.
It follows that H^4 of the singular member
maps isomorphically to H^4 of the smoothing.
The restriction of alpha to the smooth
member is zero by primitive Gysin, hence
its restriction to each singular member is
zero by this isomorphism and naturality.

Each strict-transform pencil fiber is isomorphic
to its original member, because its base
locus is a Cartier divisor in that member.
Let alpha' be the pullback to the blowup.
Its restriction to the boundary of the smooth
pencil family (union of singular fibers) is zero.
If alpha' also vanished on the smooth total
open, it would be supported on that boundary.
The cup square would then be zero, by cap
product with its zero boundary restriction.
But integral (alpha')^2=21-1/6, contradiction.
Therefore alpha' has a nonzero rational Tate
class in H^1(U,R^3 f_* Q).

This is a genuine counterexample to the proposed
implication that a Tate class in this parabolic
Leray slot comes from a level-one subvariation
of the fiber H^3. The plane itself gives an
actual cycle, but that actual cycle is not
forced to arise by the proposed lower-variation
mechanism. The sufficient source-return theorem
in section 1 still holds when its actual relative
correspondence is supplied. In particular the
counterexample does not concern the original
universal GST statement.
