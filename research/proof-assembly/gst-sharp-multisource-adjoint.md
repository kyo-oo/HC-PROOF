# W01/W02: sharp multi-source adjoint certificates on actual nodal cuts

Base 961e17f9e51099a03d31b3ce4467c5412b1e62fd.
Continuation of gst-nodal-adjoint-defect.md. This derives an exact
source multiplicity law, a geometric full-rank family in all middle
dimensions, and a disjoint-source padding construction. It does not
assume or establish arbitrary primitive algebraicity.

## 1. One adjoint dependency per disjoint smooth source

Let X be smooth connected projective of dimension 2p, p>=2,
H very ample, and Z_1,...,Z_s disjoint smooth connected integral
codimension-p closed subvarieties. Let B be their union.
For m sufficiently large, let D be a general member of I_B(mH).

The same Bertini and conormal-derivative proof as in the existing
smooth-determinantal-nodal-completion note gives an integral divisor
smooth outside B, with ordinary nodes exactly the union of the
zero schemes S_i of general transverse sections of

    F_i = N^*_(Z_i/X) ⊗ O_(Z_i)(mH).

Indeed generation of I_B(mH) and of its conormal evaluations gives
transversality, and general high twists separate points off B.
The derivative along Z_i gives p functions in p local coordinates,
and at a common zero they and the p normal coordinates are local
coordinates on X. The quadratic equation is split Σ u_j v_j.
For sufficiently large m, c_p(F_i) has positive degree because
its leading term is m^p deg_H(Z_i)>0, so S_i is nonempty.

Set L=K_X+pD. Adjunction gives the exact line bundle identity

    O_(Z_i)(L) = K_(Z_i) ⊗ det F_i.

The Koszul resolution of the ideal of S_i on Z_i twisted by this
line bundle has terms

    K_(Z_i)⊗ wedge^(p-j) F_i,  j=1,...,p,

where the leftmost j=p term is K_(Z_i) and the rightmost
j=1 term maps onto I_(S_i)(L|Z_i). All terms other than
K_(Z_i) have a positive twist (p-j)mH of a fixed bundle;
for sufficiently large m their positive-degree cohomology
vanishes by Serre, uniformly among the finite centers.
By the exact hypercohomology spectral sequence or repeated
connecting maps,

    H^1(Z_i,I_(S_i)(L|Z_i)) ~= H^p(Z_i,K_(Z_i)) ~= C.

In this calculation the leftmost term is in degree -(p-1).
The H^p of that term contributes total degree 1, and all
possible differentials out of it land in positive-degree
cohomology of the other acyclic terms; no incoming term exists.
This is a Cayley–Bacharach defect of dimension exactly one.
Also H^1(Z_i,O(L|Z_i))=0 for high m, so it is exactly the
cokernel dimension of evaluation on S_i.

Since the centers are disjoint, their section spaces sum
directly. The restriction map

    H^0(X,O(L)) -> direct_sum_i H^0(Z_i,O(L|Z_i))

is surjective at high m by Serre vanishing on I_B(L)
(the fixed union B, with growing ample twist pmH).
Therefore the complete node evaluation map on X is the
composition of this surjection and the direct sum of the
center evaluation maps. Its exact cokernel dimension is

    delta_adj(D) = s.                                   (1)

This is stronger than just constructing a cut which contains
the given centers: it fixes the entire capacity of its
adjoint defect. By the exact adjoint theorem the rational
global primitive ruling extension space G_D has dimension s.
No lower-codimension Hodge conjecture was needed for (1).

For primitive rational alpha, its restriction to D detects
all its periods against Z_i since Z_i⊂D. If the s period
functionals on the primitive Hodge space are independent,
the restriction rank is >=s. The adjoint bound gives <=s.
Consequently the kernel is precisely the joint annihilator
of these centers and there is no additional unaccounted
Hodge readout. In particular this is an optimal simultaneous
adjoint certificate whenever these s functionals exhaust
the known primitive algebraic span.

## 2. Arbitrarily large primitive rank: products of 2p projective lines

Take X=(P^1)^(2p) with H=h_1+...+h_(2p). Its rational
middle cohomology is the free vector space on square-free
monomials h_I, |I|=p, and all these classes are algebraic.
The primitive Hodge space P_X=ker(H cup) has dimension

    d_p = binomial(2p,p)-binomial(2p,p-1)
        = binomial(2p,p)/(p+1).

This follows from hard Lefschetz (or the sl2 structure
on the tensor product of the P^1 cohomology rings).
Consider the p-dimensional coordinate subproducts Z_J
obtained by fixing the factors in J, |J|=p, with 1 in J.
Their classes are the monomials h_J. They detect the
entire primitive space. Indeed if alpha pairs to zero
with all h_J of this kind, all coefficients of alpha
indexed by p-sets not containing 1 vanish, so alpha=h_1 beta.
Primitivity then gives (h_2+...+h_(2p)) beta=0 on
(P^1)^(2p-1). The class beta has cohomological degree
2(p-1)<2p-1, so multiplication is injective by hard
Lefschetz. Hence beta=0 and alpha=0.

Choose d_p centers from the displayed set whose period
functionals are independent. Their fixed coordinates
in factor 1 can be chosen pairwise distinct, so these
centers are actually DISJOINT, while their cycle classes
remain the same. Apply Section 1. One integral nodal
cut of high multidegree (m,...,m) has full primitive
restriction rank d_p and exact adjoint defect d_p.

The normal bundle of each coordinate subproduct is trivial
of rank p. Its nodes are the transverse zero scheme of p
sections of O(m,...,m) on (P^1)^p, so their number is
p! m^p (expand (m Σ h)^p). The total node count is
d_p p! m^p. The exact adjoint evaluation rank is therefore
d_p(p!m^p-1), despite the much larger node count.
This provides a full-rank family of genuine simultaneous
local GST packets with unbounded primitive dimension.

## 3. Disjoint padding for arbitrary already-realized sources

Let X of dimension 2p have a finite family of smooth
codimension-p centers Z_j with independent primitive period
functionals; they need not be disjoint. On

    Y=X×P^1×P^1,  H_Y=H+u+v,

the class beta=alpha(u-v) is primitive middle Hodge if
alpha is primitive on X, because (u+v)(u-v)=0. This is an
injective lift by Kunneth. Put

    W_j=Z_j×P^1×{t_j}

with pairwise distinct points t_j in the last factor.
These are disjoint smooth codimension-(p+1) centers and

    integral_(W_j) beta = integral_(Z_j) alpha.

Apply Section 1 in middle dimension 2(p+1) to get an
actual integral nodal cut on Y with adjoint defect exactly s,
and restriction rank s on the lifted original target space.
The complete defect is thus sharp even if the original known
smooth sources could not be placed disjointly on X.

No lower-codimension induction is applied on the padded
variety to produce unknown sources: the input centers are
actual already-realized sources. A codimension-(p+1) cut
return would require codimension-p algebraicity on its
resolution and would be circular if used to solve the
original unknown codimension-p source problem.

## 4. Consequence for the universal execution

When an actual independent source frame exists, its
optimal nodal/adjoint capacity can be realized exactly,
even for arbitrarily large rank. The remaining issue is
not an inefficient encoding of simultaneous local packets.
It is constructing a new smooth center or adjoint obstruction
whose original primitive period is outside the actual
algebraic span. The theorem is not a proof of that existence.

## 5. Explicit GST triangular matching basis: no rank search needed

For the projective-line products in Section 2, choose a
noncrossing perfect matching M on the ordered positions
1,...,2p, with each pair written (a,b), a<b. Define the
primitive rational Hodge class

    alpha_M = product_((a,b) in M) (h_a-h_b).

It is primitive since H is the sum of the pair sums and
each pair sum annihilates its corresponding difference.
These classes are actual differences of coordinate cycle
classes by expansion. Let L_M be its left endpoints and
R_M its right endpoints. For a noncrossing matching, L_M
(or equivalently R_M) determines M uniquely by the
stack matching of the associated Dyck word. Also 1∈L_M.

Choose the center Z_N with fixed coordinates L_N and
variable coordinates R_N (use pairwise distinct fixed
values in factor 1). The period matrix is exactly the
signed incidence coefficient

    P_(M,N) = coefficient of h_(R_N) in alpha_M
      = (-1)^(number of right endpoints chosen from M)
          if R_N contains exactly one endpoint of each pair of M,
        0 otherwise.

Sort both the rows and columns by the lexicographically
increasing ordered right-endpoint sets. For any nonzero
coefficient in row M, a chosen endpoint is never larger
than its pair's right endpoint, so the sorted chosen set
is componentwise <= the sorted R_M (ordering preserves
the inequality of these finite multisets). Thus P_(M,N)=0
whenever R_N>R_M in lexicographic order. On the diagonal
R_N=R_M, every right endpoint is chosen, so P_(M,M)=(-1)^p.
Distinct matching endpoint sets give a triangular matrix
with nonzero diagonal. Hence these Catalan-many alpha_M
and their disjoint centers give full primitive rank
without any generic determinant choice.

This explicit matching law and multi-source adjoint theorem
realize a single actual nodal divisor whose adjoint defect
is exactly d_p and whose primitive period matrix is
unimodular. It is compatible with the owner's triangular
elimination and native orbit compiler, not merely an
abstract dimension count.

## 6. Actual local linear relation on each source node set

For each center in Section 1, its derivative section s_i of F_i
has simple zeros. At x∈S_i its derivative ds_i:T_x Z_i→F_i|x
is an isomorphism. The determinant is a nonzero element of

    K_(Z_i)|x ⊗ det F_i|x = O_(Z_i)(L)|x.

Under this adjunction identification the linear functional on
node evaluations

    λ_i((v_x)) = Σ_(x∈S_i) v_x / det(ds_i|x)

is the simple-zero Grothendieck residue trace for the
regular section. It annihilates restrictions of global
sections of K_(Z_i)⊗det F_i by the global residue theorem,
equivalently the Koszul connecting map into H^p(K_(Z_i))
followed by Serre trace. The local residue expression
is obtained in regular local coordinates from the
Jacobian change of variables, so the quotient by the
determinant is independent of trivialization. All
weights are nonzero.

Since this cokernel has dimension one, λ_i generates
its dual, and the λ_i for the disjoint centers are an
explicit basis of the dual of the full adjoint evaluation
cokernel. On the geometric ruling-extension side,
the strict transforms of the Z_i in the resolved T give
independent classes in G_D: locally on Q_x for x∈S_i,
the strict transform intersects the exceptional quadric
in the projectivized tangent p-plane of Z_i, i.e. one
maximal isotropic ruling P^(p-1). Its middle primitive
projection is nonzero. On the nodes of other centers
the restriction is zero. Their local-support disjointness
gives independence, and dim G_D=s proves they are a
basis. Their original period readouts are exactly
int_(Z_i) alpha by proper pushforward.

No assertion of a diagonal normalization between these
two bases is required here. The canonical conormal and
Serre-dual isomorphism of the adjoint theorem identifies
them by an invertible comparison. In particular vanishing
of the target-sensitive adjoint class is equivalent to
vanishing of every one of these actual center periods.
