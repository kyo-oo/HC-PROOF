# GST D-fold: chamber winding, signed cardinal birth, and tensor rotation

Target: the unchanged canonical genuine GST hypothesis in
`GSTHodgeProofSpine.GSTHypothesis`, reached via actual original-X
native sources then the existing strict realized-word compiler. This
checkpoint uses the owner's `GSTOwnerGradedDefectAmplification`,
`GSTOwnerPrimitiveCollision`, `GSTCardinalIndexedNativeHodge`,
and the previous geometric Navigation fixed-component decomposition.
The new finite certificate is `GSTOwnerChamberWinding.lean`.
The algebraic construction and its domain of validity are separate
from the Lean polynomial layer. All varieties below are over C.

## 1. Permanent residual charge and opposite GST chambers

For a smooth projective V, define
$$
 d_p(V)=\dim_\mathbb Q(\operatorname{Hdg}^p(V)/
                   \operatorname{im}(\mathrm{cl}:CH^p(V)_\mathbb Q\to
                                      \operatorname{Hdg}^p(V))),
 \qquad D_V(t)=\sum_{p=0}^{\dim V} d_p(V)t^p.
$$
For an index outside [0,dim V], take d_p=0. This is not an assumed
source-containing permanent subspace. It measures the *actual*
missing original cycle-class image in every emergent grade at once.

Let Y be smooth projective with an algebraic G_m-action, fixed
components F_i, and a_i,b_i the negative and positive normal weight
multiplicities, respectively. Use the established BB/Brosnan algebraic
motive splitting from the branch's
`GST_20261112_full_fixed_component_Chow_defect_and_fourfold_source_birth.tex`.
An attracting cell for t->0 has codimension a_i. The opposite action
has codimension b_i. Both splittings consist of algebraic
correspondences, so their maps on Chow and Hodge exact summands
intertwine the genuine class maps. The owner graded deposit/read
dimension identity gives
$$
 D_Y(t)=\sum_i t^{a_i}D_{F_i}(t)
       =\sum_i t^{b_i}D_{F_i}(t).
$$
Thus the **actual two-chamber collision equation** is
$$
 \sum_i(t^{a_i}-t^{b_i})D_{F_i}(t)=0.                 \tag{1}
$$
The same Y is compared with itself. No cohomology-space identification
with a surrogate chart is used.

If every unknown fixed defect is D_X (actual isomorphisms or verified
algebraic defect equivalence), while every other fixed component is
already source-complete, let P(t),Q(t) be the sums of positive
monomials over these copies of X in the two chambers. If P != Q,
then (P-Q)D_X=0 in Q[t], hence D_X=0. This proves all original
cycle-class maps surjective with no premise of new sources on X.
A single isolated unknown with a_i != b_i suffices. The isolated
shift certificate is kernel checked.

One need not demand a single auxiliary chart that completely supplies
all sources. For actual relations P_i D_i = Q_i D_(i+1) on a cyclic
chain of different geometric charts, multiply recursively:
$$
 \left(\prod_iP_i\right)D_0
   =\left(\prod_iQ_i\right)D_n.
$$
As soon as D_n=D_0 and the two total polynomial charges differ, the
entire original graded residual vanishes. This is the new closed
cardinal D-fold winding law (`winding_transport`, `winding_birth`).
A chart with only some grades proven can be split into its known zero
and unknown coefficient channels.

### A strictly weaker multi-chart birth test

Evaluate actual chamber equations at one positive integer B. Each
unknown d_j=D_j(B) is nonnegative and d_j=0 iff every coefficient
vanishes. Write the actual linear relations as Md=0. If a signed
row combination c has (c^T M)_j>0 for every unknown channel j, then
0=c^T Md is a sum of nonnegative terms with positive coefficients,
so every d_j=0. For example neither row of
M=((3,-1),(-2,3)) is entirely positive, while their sum (1,2) is.
This is a **certificate pattern**, not a claim of geometric realization.

Even exact equations can be weakened: if only Md<=0 is certified
and c>=0 with c^T M>0 componentwise, the same argument works. The
nonnegative sum is <=0. The source maps are unchanged; see
`positive_budget_birth`, `graded_chamber_birth` and
`chamber_native_source`. The last derives surjectivity of the original
linear maps from finite-dimensional quotient rank zero.

## 2. Full local surgery accounting (arbitrary weights, multiplicities)

Let C be a smooth closed invariant center in smooth projective Y,
of codimension c>0. For a connected component F of C^(G_m), write
a for the negative tangent weight count in C along F. The weight
decomposition of N_(C/Y)|_F has multiplicities m_w. Put
n=sum_(w<0)m_w, z=m_0, p=sum_(w>0)m_w, c=n+z+p.
Write I(s,l)=sum_(j=0)^(l-1)t^(s+j) (zero for l=0).

For every nonzero weight w the additional fixed component of the
equivariant blowup is P(N_w)->F. In a local projective blowup chart
with chosen normal direction of weight w, the radial coordinate has
weight w; the other normal direction ratios have weights u-w.
The tangent directions inside P(N_w) have weight zero. Thus its
negative count is
$$
 a+1_{w<0}+\sum_{u<w}m_u.
$$
By the actual projective-bundle formula this component contributes
t^a I(1_{w<0}+sum_(u<w)m_u,m_w) D_F(t).

The negative w blocks cover exponents 1,...,n without gaps.
The positive w blocks cover n+z,...,c-1 without gaps. If z>0,
the zero-weight exceptional part belongs to the strict transform
of the original ambient fixed component. That strict transform is
the blowup of that fixed component along F of codimension z (and
simultaneously along any other disjoint fixed center components).
Its new defect contribution is t^a I(n+1,z-1)D_F, by the actual
blowup motive formula. Consequently the total *change* from F is
$$
 t^a[I(1,n)+I(n+1,z-1)+I(n+z,p)]D_F
     =t^a I(1,c-1)D_F.                            \tag{2}
$$
When z=0, F was itself an ambient fixed component (its zero
tangent weights in C and Y agree). It disappears on blowup.
Subtract its original t^(a+n)D_F. The replacement change is
$$
 t^a[I(1,n)+I(n,p)-t^n]D_F=t^a I(1,c-1)D_F.       \tag{3}
$$
This signed subtraction is necessary including n=0 or p=0. Equations
(2),(3), and arbitrary weight block concatenation are checked in Lean.

Summing F recovers I(1,c-1)D_C in either chamber. In particular
the opposing chamber relation changes by I(1,c-1) times the opposing
relation for the center. Therefore any finite equivariant smooth
blowup sequence, and its inverse steps where defined, only add
these already valid relations. It cannot create an independent
unbalanced charge for an arbitrary input defect merely by forgetting
one of the exceptional fixed components. This local law applies to
a center with its own nontrivial torus action, not merely product
charts or centers with trivial action.

Example: B=P^N, X subset B smooth codimension c, Y the blowup of
B x P^s along X times a fixed point. Choose all s+1 coordinate
weights distinct and let the chosen point have order rank k0.
The fixed strict transform of B contributes t^k0 I(1,c-1)D_X.
The additional exceptional X over lower coordinate ranks k<k0
contributes t^(k+1)D_X; those at higher ranks k>k0 contribute
t^(c+k-1)D_X. Their exponents exactly partition 1,...,c+s-1.
This holds for every k0, every s, and the opposing action, so
dimensionlessness or unlimited extra axes alone does not produce
the required asymmetric return.

Equivariant weak factorization, when applicable, extends the
bookkeeping statement to an equivariant birational zigzag, introducing
only the other center relations. This does **not** rule out a genuine
geometric comparison with independently new center relations or
non-birational changes of action. It rules out an artificial excess
caused by the weight counting itself.

## 3. Tensor rotation: actual algebraic source returns

Let A_i (i=1,...,k) be complex vector spaces of ranks a_i>=2. Let
T in tensor_i A_i^* be a multilinear tensor. On
P=product P(A_i) its vanishing defines a hypersurface Y. Write
B_i=product_(j!=i)P(A_j) and L_i=O(1,...,1) on B_i.
The contraction X_i on B_i is the zero scheme of the section of
A_i^* tensor L_i given by T. Equivalently X_i is the locus where
T vanishes for *every* coordinate in the i-th fold.

Assume Y is smooth. Then each nonempty X_i is smooth of expected
codimension a_i. Indeed if the derivative of this section does not
surject at x in its zero locus, a nonzero annihilator in A_i gives
a singular point (x,[v]) on Y; derivative in the projective direction
vanishes there because the section is zero. Conversely Y is smooth
if one nonempty X_i is regular smooth: away from X_i the derivative
in the projective A_i direction is nonzero on its hyperplane fiber,
and on X_i section transversality guarantees a nonzero derivative
at every projective direction. Empty X_i is also allowed, with Y
a projective bundle over B_i.

The actual Cayley/incidence algebraic motive splitting (the same
projective-incidence theorem used in the branch's Cayley route) gives
$$
 h(Y)\simeq\bigoplus_{j=0}^{a_i-2}h(B_i)(j)\oplus
                    h(X_i)(a_i-1).
$$
Here twists denote the cohomological grade shift upwards. The bases
B_i are products of projective spaces. Therefore
$$
             D_Y(t)=t^{a_i-1}D_{X_i}(t)             \tag{4}
$$
for every i. In particular source existence transfers between all
the real contraction loci, in every grade. This is not a merely
formal change of the GST carrier.

To see the **same-X cycle return** explicitly, define F_i=X_i x
P(A_i), embedded by j_i in Y, and let p_i:F_i->X_i. On cohomology
and Chow define native maps
  E_i=(j_i)_*(p_i)^*,    R_i=(-1)^(a_i-1)(p_i)_*(j_i)^* .
The pullback in Chow is the regular Gysin map. The normal bundle
sequence on F_i is
  0 -> N_(F_i/Y) -> p_i^*(A_i^* tensor L_i)
     -> p_i^*L_i tensor O(1) -> 0.
The degree-(a_i-1) top Chern class on each projective fiber has
coefficient (-1)^(a_i-1). The self-intersection formula and fiber
push therefore give R_i E_i=id. The same R_i annihilates the
base channels in its own incidence decomposition since those use
powers h_i^j with j<=a_i-2. For the decomposition with a different
index l, the base channels are themselves algebraic, since B_l
is a product of projective spaces. Thus for an original class x,
 E_i x = E_l R_l E_i x + beta,
where beta is an actual base-channel class in Hodge degree. It
has an algebraic representative. Applying R_i gives
$$
  x = R_i E_l(R_l E_i x)+R_i\beta .
$$
If w is any actual cycle on X_l representing R_l E_i x, an actual
cycle on the unchanged X_i is
$$
  R_i E_l(w)+R_i(b), \qquad \mathrm{cl}(b)=\beta.    \tag{5}
$$
All maps are algebraic pull-push maps, and the base term is explicit
in the incidence decomposition. The owner abstract exact return
with two carrier charts is checked as `rotation_native_return`.

### Unconditional scoped geometric theorem

Let n_i=dim X_i=sum_(j!=i)(a_j-1)-a_i. If some X_l is empty
or has dimension <=3, all its Hodge classes are algebraic (divisor,
point, fundamental classes and hard Lefschetz), so (5) proves
rational algebraicity in every grade of each X_i. This includes
arbitrarily large source dimensions, not just the surface case.

Concrete whole family: three factors of ranks (6,6,4); take a
general tensor in C^6* tensor C^6* tensor C^4*. The incidence X_3
is the smooth complete intersection of four (1,1) divisors in
P^5 x P^5 (dimension 6). The rotated X_1 is the smooth intersection
of six (1,1) divisors in P^5 x P^3 (dimension 2).
General smoothness follows from basepoint-free Bertini. The
same-X cycle return in (5) proves every rational Hodge class of
X_3 algebraic. In this family X_3 fibers over P^5 with generic
fiber P^1, but rank-drop fibers P^2 (the rank-drop locus of a
general 4x6 matrix of linear forms has dimension 2). Thus it is
not merely a projective bundle argument.

For arbitrary ranks (c+r,b,c), r>=1, a regular tensor gives
dim X_3=c+r+b-2-c=r+b-2, independent of c,
and dim X_1=b-r-2. To grow the original dimension while keeping
the opposite dimension <=3 take b=r+2+d with 0<=d<=3, r unbounded.
Then dim X_3=2r+d and X_1 has dimension d. For each r choose c>=2.
Smoothness of a general T follows by basepoint-free Bertini;
if a given contraction dimension is negative it is empty.
Thus this is an explicit unbounded-dimensional actual geometric
source family, with the usual strict-word compiler applicable on
each original member.

### Why this is not yet a universal tensor embedding

If X_i is a contraction as above, projection of X_i forgetting any
other factor j has linear-projective fibers. Thus if X_i is irreducible
and non-uniruled this projection is generically zero-dimensional,
hence birational onto its image. Put S=sum_(ell!=i,j)(a_ell-1).
Then S>=n_i, and if S=n_i the image is the full product of the
remaining factors, so X_i is rational. For nonrational non-uniruled X_i
we have S>=n_i+1. Since n_i=(a_j-1)+S-a_i,
$$
                    n_j=2S-n_i-2\ge n_i.
$$
Consequently a dimension-lowering pure multilinear rotation does
not realize every arbitrary projective X. Adding formal slots does
not change this geometric test. This is not a disproof of the target
hypothesis or of a different, nonlinear GST fold.

The remaining construction is now more specific than a general
source-existence request: produce actual grade-sensitive chamber
budgets/relations with a positive signed certificate or unequal
closed winding, or a nonlinear incidence rotation whose opposite
source is independently controlled, for the unrestricted original
X. The equivariant blowup and pure multilinear classes have been
accounted for exactly, and the scoped tensor-source result above
does not supply such arbitrary chart existence.
