# Which special cuts can supply a new GST primitive source?
Base: 00858af48470bba0dc62b36bc580946f5996aa52.
This tests the actual original-X controlled-excess construction. The
conclusion is a no-new-source theorem for a specific general construction
and a sharp local model. It does not assert the universal source theorem.

## 1. A general cut through known smooth middle cycles creates no new period

Let X be smooth connected projective over C, dim X=2p with p≥2, h
very ample. Fix disjoint smooth connected p-dimensional subvarieties
Z₁,…,Z_s and blow up their union: π:B→X with exceptional divisors E_i.
For large k the line bundle L=π*O_X(kh)⊗O_B(−Σ E_i) is ample and
globally generated (relative ampleness of the blowup and generation
of the twisted ideal). Take p−1 general sections, so their common
zero locus W̃⊂B is a smooth ample complete intersection of dimension
p+1. These sections come from degree-k equations on X containing the
imposed centers. The image W is the original complete intersection:
away from the centers the equations and their transforms agree, no
component of the expected dimension can be contained in the centers,
and the general cuts on the blowup and on each E_i have the stated
dimensions by Bertini. W̃→W is birational.

Weak Lefschetz through these smooth ample cuts gives the isomorphism
H²(B,Q)→H²(W̃,Q), since the final dimension p+1 is at least 3.
The blowup formula gives

    H²(B,Q) = π*H²(X,Q) ⊕ ⊕_i Q[E_i].

This decomposition and restriction respect Hodge type. Under proper
push of divisors from W̃ to X, the two kinds of classes give:

* an inherited divisor D contributes (kh)^(p−1)cl(D), by the projection
  formula and π_*[W̃]=[W];
* E_i|_W̃ contributes [Z_i] itself. Over the generic point of Z_i the
  p−1 equations cut the exceptional P^(p−1) by independent hyperplanes,
  hence a single reduced point. Their independence is generic by
  generation of the conormal bundle by the degree-k ideal sections.
  Components over smaller subsets drop dimension and push to zero.

Thus the entire cohomological image of divisor pushes is exactly

    (kh)^(p−1)A¹(X) + span_Q {cl(Z_i)}.

For a primitive middle α, hα=0 kills the inherited summand. If its
periods on the imposed Z_i are zero, EVERY divisor pushed from this
resolved cut also has zero α-period. This remains true if one uses
another resolution of the same normal W: any pushed divisor is a
Weil divisor on W, and its strict transform on W̃ has the same push
to X (exceptional components with lower-dimensional image are killed).
In fact smoothness of the displayed ample strict transform suffices;
generality was used to guarantee it and the generic degree on E_i.

So imposing an already-known ambient center and then taking a
general ample controlled-excess cut cannot manufacture a new primitive
class. Splitting the local equations, increasing k, or using a
different resolution of the same cut does not fix this. The missing
input is a truly new global divisor class, not another local branch.

## 2. Isolated nodes below middle dimension do not fix the obstruction

For any normal complete intersection W of p−1 ample equations whose
classes are positive multiples of h, the primitive period of a Weil
divisor factors through Cl(W)_Q / Pic(W)_Q. To see the Cartier part
vanish, restriction H²(X,Q)→H²(W,Q) is an isomorphism even if the
successive ample cuts are singular local complete intersections.
Indeed on the affine complement U in a d-dimensional intermediate cut
the shifted constant sheaf Q_U[d] is perverse for a pure lci; Artin
vanishing gives H_c^i(U,Q)=0 for i<d. The restriction sequence gives
the isomorphism in degrees i<d−1. Iterate in degree 2, since each
intermediate ambient dimension is at least p+2≥4. The cap-product
projection formula then sends the first Chern class of any Cartier
divisor on W to a multiple of h^(p−1) times a degree-two class of X,
which has zero primitive period. See
[de Cataldo–Migliorini, Artin and Lefschetz](https://arxiv.org/abs/0712.0349).

By Grothendieck parafactoriality, a normal lci regular in codimension
≤3 is locally factorial ([SGA 2 XI, 3.13–3.14](https://jcreinhold.github.io/sga/ii/11-application-to-the-picard-group.html)).
If p≥3, isolated nodes in W of dimension p+1≥4 meet this condition,
so Cl/Pic is zero: no primitive period can result from any resolved
divisor there. More precisely, such a cut needs a nonfactorial point
of codimension at most 3, not merely a nonempty singular locus.
This does not contradict [Thomas's nodal hyperplane criterion](https://arxiv.org/abs/math/0212216):
his higher-dimensional hyperplane detects cohomology in general
codimension, whereas this is the specialized divisor-source route
on a (p+1)-fold. In dimension three a node can genuinely carry a
Weil divisor defect, but its analytic rulings do not on their own
supply an algebraic global divisor or a nonzero original-X period.

## 3. The exact local geometry at the attainable boundary

For a single smooth middle center Z, along Z the p−1 first normal
derivatives form a map O_Z^(p−1)→N*_{Z/X}(kh). The globally generated
normal system is transverse to the matrix rank strata for general
sections. Rank p−2 is a corank-one stratum of codimension 2 in Z;
rank ≤p−3 has expected codimension 6. At the corank-one stratum
first eliminate p−2 regular equations. In the remaining smooth
ambient chart Z has two normal coordinates u,w, and the last
equation is u a+w b. Transversality makes a,b independent along
Z there, giving actual analytic coordinates. Thus W is the product
of the three-dimensional node ua+wb=0 with the smooth (p−2)-
dimensional stratum. This is the dimension at which divisor
defects can occur. The imposed Z gives the Weil divisor (u,w).

The blowup of the transverse node has exceptional quadric
P¹×P¹. The strict transform of (u,w) meets it in one ruling,
and the exceptional normal bundle has degree (−1,−1).
A divisor pulled back from the node has zero bidegree on that
quadric; adding exceptional multiples changes both degrees
equally. The unequal degrees (1,0) of the ruling demonstrate the
local defect even modulo rational Cartier classes. Section 1
explains why this real local defect can nevertheless carry only
the already imposed global cycle.

## 4. Positive calibration: a plane on an even-dimensional hypersurface

Let X be smooth of degree d≥2 in P^(2p+1) containing a linear
P^p with class z. For p−1 general hyperplanes containing it,
differentiate along the plane as above with k=1 (the linear
equations of the plane generate the conormal twist).
The normal sequence is 0→N→O(1)^(p+1)→O(d)→0. Hence the
rank-drop locus has class c₂(N*(1))=(d−1)² h² on the plane by
Thom–Porteous. In fact the last cut is a hypersurface
uA+wB=0 in P^(p+2), so the node stratum is the complete
intersection A|_Z=B|_Z=0 of degree-(d−1) forms, transverse by
genericity for the same normal system. For p=2,d=3 this
gives exactly four ordinary nodes, not a single isolated
high-dimensional node misused as a divisor detector.

The primitive class supplied on X is z−h^p/d. It is primitive
because H^(2p+2)(X,Q) is the ambient line and the resulting
ample degree is zero. Its square is

    ∫_X (z−h^p/d)² = c_p(N)[Z] − 1/d = (−1)^p(d−1)^(p+1)/d,

using the coefficient of t^p in (1+t)^(p+1)/(1+d t), the
self-intersection formula, h^p·z=1, and h^(2p)=d numerically.
For the cubic fourfold the square is 8/3. The detector is
genuine, but in this benchmark we deliberately supplied the
plane; the construction does not find such a cycle for an
arbitrary target α.

## Next exact test

For the same-X controlled-excess route, look for a special cut
whose resolved divisor space has a class OUTSIDE the inherited
plus imposed-center span, and test its pushed primitive period.
In high dimension isolated nodes cannot do it, and the general
conifold stratum around an old center alone cannot do it either.
One must prove new globally algebraic defect, not just local
nonfactoriality. Keep the independent small-Chow symmetry
route open when the special cut cannot meet this test.

Lean: GSTSpecialCutDefectBudget checks the Chern coefficient
and primitive pairing calculations. Wolfram independently checks
the arithmetic, not the geometric Bertini, Lefschetz or
parafactoriality steps.
