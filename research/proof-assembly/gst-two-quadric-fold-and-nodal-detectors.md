# A single graph fold and optimal two-node detectors on intersections of two quadrics

Base `eaa9c0c4202d450f4b32a97a8a9e804308b83ba9`. Let X be ANY smooth
complex complete intersection of two quadrics in P^(2p+2), p>=2. Write
h=c_1(O_X(1)) and L=2p+3. All cycle and cohomology statements are rational.
The fold calculation also works for p=1. The integral nodal-cut conclusion
below uses p>=2. This is a geometric theorem on a family, not a claim that
an arbitrary projective variety is such a complete intersection.

## 1. The original-X maps and their independent directions

Choose a nonsingular pencil member; such members exist by Bertini away from
X and independence of the gradients on X. A singular member cannot have
kernel dimension >=2: the second quadric would have a zero on its projective
kernel, making a singular point of X. For a one-dimensional kernel the
other quadratic form is nonzero on it for the same reason, so the derivative
of the determinant in the pencil direction is nonzero. The L roots are
distinct. Simultaneous diagonalization follows by taking the eigenbasis
of the self-adjoint operator relative to a nonsingular member; each simple
eigenline is nonisotropic by orthogonality and nondegeneracy. Choose a
coordinate on the pencil with all roots finite. In suitable coordinates,

    X : sum x_i^2 = sum a_i x_i^2 = 0,     a_i distinct, 1<=i<=L.

For each i, projection forgetting x_i maps X to the smooth even quadric

    Q_i : sum_{j!=i} (a_j-a_i)x_j^2=0  in P^(2p+1).

The center e_i misses X. The map pi_i is finite flat of degree two: locally
over the base its equation is monic quadratic in the missing coordinate.
It is branched on the second quadratic section sum_{j!=i}x_j^2=0.
Let r_i^+, r_i^- denote middle plane classes of the opposite rulings on
Q_i. Put delta_i=pi_i^*(r_i^+-r_i^-). These are actual rational cycle
classes on X. On Q^(2p) the two plane classes sum to h^p, and their
difference has square 2(-1)^p (the standard middle intersection form,
also obtained by intersecting general planes from each ruling).
It is killed by h. Consequently delta_i is primitive and

    int_X delta_i^2 = 4(-1)^p.

The coordinate sign involution s_i is the deck map of pi_i, so it fixes
delta_i. Each s_j with j!=i induces one reflection on Q_i, exchanging
its two rulings, so it negates delta_i. Indeed the two families of maximal
isotropic spaces are the two special-orthogonal orbits, interchanged by an
orthogonal transformation of determinant -1. This is independent of the
sign choice of a projective representative because the quadratic space
has even vector dimension. Different delta_i are orthogonal by invariance
of intersection under a sign change; their displayed nonzero squares give
independence. They are all perpendicular to the ambient h^p.

For completeness, the topological Euler number of X is

    4 [t^(2p)] (1+t)^(2p+3)/(1+2t)^2 = 4(p+1).

The first equality is Gauss–Bonnet with the tangent-normal sequence; the
second follows from coefficient substitution t=u/(1-u) in the residue,
leaving [u^(2p)](1-u^2)^(-2). By weak Lefschetz and duality, outside middle
degree there is one line in every even degree and zero in odd degree.
There are 2p nonmiddle even degrees. Hence b_(2p)=2p+4=L+1. The L
orthogonal delta_i are a basis of the ENTIRE primitive middle cohomology.
No assertion about a very-general fiber or nonjumping Hodge loci is needed.

## 2. One independent seed with an explicit Krylov determinant

Let F(t)=product(t-a_i). Choose w_i with w_i^2=1/F'(a_i). A p-plane P
on the original X is given by

    x_i = w_i q(a_i),    deg q<=p,   q nonzero modulo scalar.

Evaluation is injective and sum a_i^j/F'(a_i)=0 for 0<=j<=L-2 by
Lagrange interpolation. Applying this to q^2 and t q^2 verifies both
equations. The map pi_i restricts to a linear isomorphism of P onto a
maximal p-plane in Q_i (its projection center misses P). By projection
formula its period against delta_i is +1 or -1, because a plane class has
pairing +1 or -1 with the ruling difference. Choose the signs of delta_i
so all these periods equal one. Since int_X h^(2p)=4 and int_P h^p=1,

    [P] = h^p/4 + ((-1)^p/4) sum_i delta_i.

The actual finite correspondence Gamma = sum_{i=1}^L i Graph(s_i) acts by
T=sum i(s_i)_* on singular cohomology and N=sum i(s_i)_* on cycles.
Proper functoriality gives cl(NZ)=T cl(Z) on every cycle. With
W=L(L+1)/2, its eigenvalues are W on h^p and 2i-W on delta_i.
All are distinct since W>L. The columns [P],T[P],...,T^L[P] therefore
have determinant equal, up to ordering/sign, to the product of their
nonzero seed coordinates times the Vandermonde of these L+1 eigenvalues.
This proves cyclicity for the full middle space. In every nonmiddle
codimension 0<=j<=2p the native hyperplane seed h^j spans its line, and
above the dimension the zero seed spans the zero space. The same Gamma
works in all degrees; the powers are repeated actions of genuine graphs.
On ordering and adjoining the square roots these formulas work relatively
over the smooth diagonal parameter family. No fixed labeling over the
unmarked moduli space is required by the fiberwise quantifier.

The corresponding Lean interfaces are
`RealizedFiniteClosedCorrespondence.graphRealized`,
`RealizedCorrespondenceKrylovCertificate.nativeOrbit_cycleClass`,
`FiniteSpectralFamily.eq_top_of_cyclic_seed`, and
`GSTHodgeProofSpine.closeFamily`. Here the first three names are in their
respective module namespaces. The new geometry above supplies, in classical
Betti/Chow theory on this family, precisely the graph action, seed and
spectrum those interfaces require. It is not a Lean definition identifying
the branch's canonical geometric data.

## 3. A bank of integral degree-one cuts, two nodes per cut

For each i choose a general point u on Q_i away from the branch. Let
D_i be the pullback of the tangent hyperplane section of Q_i at u.
Choose maximal planes from both rulings through u. Both lie in the tangent
hyperplane by isotropy. Their inverse images are algebraic p-cycles
supported on D_i whose signed difference pushes forward from D_i to the
class delta_i on X. Thus if int_X alpha delta_i !=0, then alpha restricts
nontrivially to D_i, and to at least one of the two cycle supports.
Since delta_i span the primitive space, these L fixed cuts suffice for
every nonzero rational primitive alpha.

In fact the branch's actual stable-base image Z_S for these two points
equals D_i. On the double cover the graded sections of O_X(k) decompose
as A+x_i B, with A a section of O_Q(k) and B of O_Q(k-1), by the monic
quadratic equation. In the two neighborhoods over u, x_i is a unit with
opposite local values. Vanishing to order 2k at BOTH lifts is therefore
equivalent to the same order of vanishing at u for A and B separately;
one can also add and subtract the deck translates. In affine quadric
coordinates around u we have x_0=1 and the tangent coordinate x_last
equals a nondegenerate quadratic polynomial in the other affine coordinates,
homogeneous of degree two. A homogeneous form of degree k restricts on
this chart to a polynomial of degree at most 2k. Its part in degree 2k
can only come from x_last^k. (Forms exhaust all sections by the hypersurface
sequence.) Thus A is a multiple of that tangent equation to power k, and
B=0 since its maximum degree is 2k-2. This proves for EVERY k>=1 that
H^0(X,I_S^(2k)(k)) is exactly the line generated by D_i^k (ordinary
fat points, ideal sheaf powers). On the blowup of S its divisor is
k times the strict transform of D_i because each singularity has
multiplicity two. The stable base locus of the branch's H-2E is exactly
this strict transform, hence Z_S=D_i. This verifies the original stable-base
definition directly, even when the linear system has no moving part.
An explicit construction with dim Z_S=p is given in section 6.

Here is an explicit genericity and singularity check. A hyperplane has
coefficients b_j. Up to one nonzero constant, the determinant of the
pencil restricted to this hyperplane is the binary form of degree L-1

    B_b(t) = sum_j b_j^2 product_{k!=j}(t-a_k).

Indeed it is the bordered determinant for restricting a diagonal form to
b-perpendicular, or the adjugate quadratic form in b. The formula holds
also at t=a_j by polynomial identity. Scaling and coordinatewise
squaring followed by Lagrange interpolation map b onto the projective
space of such binary forms. To construct D_i take
B_b(t)=(t-a_i)^2 C(t) with C of degree L-3, simple roots, avoiding all a_j.
Set b_j^2=B_b(a_j)/F'(a_j), hence b_i=0 and b_j!=0 for j!=i.
On the smooth base quadric Q_i, b is the tangent hyperplane at
u_j=b_j/(a_j-a_i) for j!=i: the double-root condition gives
sum_{j!=i} b_j^2/(a_j-a_i)=0. The quadratic zero being exactly double
gives sum_{j!=i} b_j^2/(a_j-a_i)^2 !=0 by differentiating B_b/F.
Thus u misses the branch and has two distinct lifts.

The restricted quadric over t=a_i has radical span(e_i,u).
Intersecting this radical line with the second quadric gives exactly
the two lifts. Each is an ordinary double point, since a tangent
hyperplane section of a smooth quadric has a nondegenerate quadratic
singularity and the covering is etale there. There are no other
singularities: any singular point of the base locus of the restricted
pencil lies in the radical of some member; a simple determinant zero has
one-dimensional kernel on which the other form is nonzero by the
determinant derivative. The roots of C are simple, and the leading
coefficient is nonzero. Finally the ample section is connected, e.g.
by the negative ample line bundle sequence and Kodaira vanishing. It is a
hypersurface in a smooth variety, regular in codimension one for p>=2,
and hence normal by the Cohen–Macaulay property. Connected normal
therefore means integral. This explicitly gives m=1 on the ORIGINAL X.

## 4. The complementary mechanism for hyperplanes avoiding coordinate vertices

For b_i all nonzero, the restricted pencil has no corank-two fiber
(a nonsingular quadratic form restricted to a hyperplane has radical
dimension at most one; at t=a_i its restriction is nonsingular).
Choose the parameter at infinity away from discriminant roots. The only
possible extra channel in degree H_(2p)(D) comes from the orientation cover
of the smooth restricted pencil fiber Q^(2p). It contributes if and only
if B_b is a square up to scalar. Here are the details without assuming D
smooth. Apply (1) of `gst-quadratic-incidence-return.md` to D as base
locus of its pencil in P^(2p+1), r=2. The dimension of H_(2p+2) of its
incidence equals 1+dim H_(2p)(D). Over the smooth open of the parameter
P^1 the projected fiber channel has j=p, and in the indicated degree its
coefficient is top BM homology H_2 of the orientation cover, anti-invariant.
This is zero for a connected cover (the complex orientation fixes the
fundamental class), one-dimensional for a split cover. The cover has
function field given by sqrt(B_b), since the rulings of an even split
quadratic space transform by the determinant sign after diagonalization.
Every corank-one boundary fiber in this pencil has odd quotient rank
and no extra channel at all. Projected localization therefore identifies
projected homology with that of the open. The unprojected inherited
incidence contributes two lines in degree 2p+2 (base P^1, fiber dimension
2p). Hence H_(2p)(D) has dimension one in the nonsquare case, two in the
square case. This count also applies to any pencil of this type with
corank at most one, including coordinate hyperplanes of parameters b with
some zero entries, as long as no corank-two fiber occurs.

The inherited line on D is the intersection of [D] with h^(p-1); it pushes
to h^p on X and pairs to zero with every primitive class. In the square
case write B_b=g^2, so b_i=epsilon_i w_i g(a_i) and deg(g)<=p+1.
The hyperplane contains the sign translate of P from section 2 with
the same epsilon_i, again by interpolation. This plane has nonzero
primitive part. The image on X is exactly two-dimensional in this case
and there is precisely one primitive period on D. For a general
square with deg g=p+1 and simple roots avoiding the a_i, the singular
points are the p+1 points x_i=epsilon_i w_i (g/(t-z))(a_i) for g(z)=0.
Indeed the tangency condition is b_i proportional to (a_i-z)x_i, and the
pencil base equations hold by interpolation. They are ordinary nodes:
the conormal of the plane twisted by O(1) is generated by the linear
hyperplanes containing it (its ideal is generated by linear forms), so
a general first normal derivative is transverse to zero. In local
coordinates along and normal to the plane the Hessian has an invertible
mixed block there. Bertini gives smoothness outside the plane. This
explains the difference between the square cuts with p+1 nodes and the
two-node tangent pulls of section 3, which have b_i=0 and corank two.

## 5. Lower bound for a nodal hyperplane detector

A corank-two fiber of the restricted pencil has a radical P^1. The other
form cuts that line in two points counted with multiplicity; it cannot
vanish identically there if D has only isolated singularities. If the
two coincide the singularity is not an ordinary node. Indeed the other
quadric has nonzero differential at the base point on the hyperplane
(otherwise both original differentials would be proportional to the same
hyperplane covector, violating smoothness of X). Its smooth zero set
then has the radical-line tangent in its tangent space, because the
restriction has a double zero. The Hessian of the singular quadric
restricted to that smooth zero set has this tangent in its kernel.
Thus a nodal hyperplane with just one node cannot have a corank-two
member. Higher corank is impossible since the original pencil has at
most a one-dimensional kernel and restriction to a hyperplane adds at
most one to the corank.

For corank at most one, each multiple determinant root corresponds to
a singular point: its kernel point satisfies the other form by the first
determinant derivative. Conversely an ordinary node gives exactly a
double determinant zero. To see its multiplicity, the local equation of
the pencil incidence near the kernel point simplifies by eliminating a
nondegenerate quadratic block to a sum of squares in the fiber coordinates
plus a unit times the local determinant. Its Hessian is nondegenerate
at a multiple root exactly for multiplicity two. On the other hand,
near a node of D the other member has nonzero differential, so choose it
as the local coordinate v. After replacing the pencil coordinate by
s plus a regular analytic function, its incidence equation becomes
g(z)+sv=0 where g is the equation of D in the smooth v=0 slice.
Its Hessian is nondegenerate exactly when g has an ordinary node.
Distinct singular pencil parameters cannot give the same base singular
point since the two differentials on the hyperplane cannot both vanish.
With precisely one node its determinant therefore has one double root
and the remaining roots simple. It has degree 2p+2, hence is nonsquare.
Section 4 gives zero primitive detection. A smooth cut also has zero
primitive restriction by weak Lefschetz, duality and projection formula.
Two nodes are consequently optimal among degree-one integral nodal cuts.

If one uses the branch's rank bound in `gst-nodal-adjoint-defect.md`,
one node cannot work at higher multiples either: K_X + p m h =
(1+p(m-2))h is very ample for m>=2, so evaluation at a single node is
onto and the adjoint defect is zero. This last all-m lower bound uses
that additional branch result; the construction and the degree-one
optimality above are independent of it.

## 6. Prescribing a minimal-dimensional stable base

For each nonzero primitive alpha one of the sign translates P' of the seed
plane has nonzero period: all iterates of the graph word are linear
combinations of these translates and span the middle space. Fix this P'.
For every m>=4p take a general D containing P' in |mH|. It is integral
nodal and smooth off P': the linear ideal of the plane gives a generated
twisted system which separates off-plane points and tangent vectors for
m>=2, and the generated first normal derivatives of a general member
have transverse zero scheme. The mixed-block Hessian argument of section
4 gives nodes. The number of nodes is

    s(m)=[t^p](1+(m-1)t)^(p+2)/(1+(m-2)t)^2
        = sum_(j=0)^p (j+1)(m-1)^(p-j).

Use the normal sequence of the plane in the intersection of two quadrics,
dualized and twisted by m. For the coefficient calculation substitute
t=u/(1-(m-1)u) in the residue to get [u^p]1/((1-(m-1)u)(1-u)^2).

Write N for the normal bundle of P' in X. N(1) is globally generated:
N(-1) is the kernel of a surjection O^(p+2)->O(1)^2. Each triple of
columns gives a relation with coefficients its signed 2-by-2 minors.
These relations generate each fiber of the kernel after twisting by two,
as is seen using any invertible two-column minor. Contract these sections
with the first derivative in N^*(m). Since its zero scheme S is transverse,
the contractions generate I_(S/P')(m+1). Thus (m+1)h-sum E is nef on
the point blowup of P'. A nonzero restriction to P' of any section of
I_S^(2k)(kmH) would have strict-transform divisor class kmh-sum mu_s E_s
with mu_s>=2k. Intersecting with this nef class to the power p-1 gives

    0 <= k [m(m+1)^(p-1)-2s(m)].

But 2s(m)/m^p >= 2(1-1/m)^p >=3/2, whereas
(1+1/m)^(p-1)<=1/(1-(p-1)/m)<=4/3. Hence every such section vanishes
on P'. Off P' the globally generated I_(P')^2(mH) has a section nonzero
at any designated point; its k-th power meets the fat-node conditions.
The stable base image is exactly P': the exceptional points map to S
already in P', and the closure of the forced P' away from S supplies
the entire plane. Thus for this high-degree construction dim Z_S=p
and alpha restricts nontrivially to Z_S on the original X. The explicit
bound and conormal degree here are for TWO defining quadrics.

Self-review: the cohomological degree on D is 2p, paired with H_(2p)(D)
by universal coefficients; no Poincare duality on singular D is used.
The two-node calculation constructs cycles on D, not classes in the
cohomology of a two-point set. The graph word is a sum of finite graphs;
the pi_i are used for geometric source construction and not assumed to
be endomorphisms of X. These proofs are classical calculations, not a
new Lean build or a universality assertion.

## Coordinate check on a fourfold

Take p=2, label a_j=j for j=-3,...,3, and let the hyperplane be
sum_(j!=0) x_j=0. Here i=0, b_0=0, b_j=1 otherwise, and

    B_b(t)=F'(t)-F(t)/t=2 t^2 (t^2-7)(3t^2-7).

There is exactly one double determinant root and its restricted form has
corank two. The two nodes have x_j=1/j for j!=0 and
x_0=+/- 7 sqrt(-1)/(3 sqrt(2)). In these coordinates the three required
equations are sum_(j!=0) 1/j=0, sum_(j!=0) j/j^2=0, and
x_0^2+sum_(j!=0) 1/j^2= -49/18+49/18=0.
For alpha=delta_0, either ruling plane on Q_0 pulled back into D has
period +2 or -2, since on Q^4 a plane has self-intersection 1 and
intersection 0 with a general opposite plane. Thus this is an explicit
original-X nonzero target period on the actual two-node stable base image.
Wolfram independently returned the displayed determinant factors and 49/18.

## 7. Exact hyperplane ranks and two simultaneous cuts

The two-node detectors also give a direct reconstruction on primitive
middle cohomology. In the notation of section 3 put Z_i^+ and Z_i^- equal
to the inverse images of the two chosen maximal planes. Their sum in
cohomology is h^p and their difference is delta_i. Orthogonality gives

    alpha = ((-1)^p/2) sum_i (integral_(Z_i^+) alpha) delta_i.

There is a more efficient choice if one wants to use as few hyperplanes
as possible simultaneously. For ANY nonzero hyperplane b define J(b) as
the indices i where the restricted pencil has corank two. Equivalently
b_i=0 and sum_(j!=i) b_j^2/(a_j-a_i)=0: the vertex e_i lies in the
hyperplane and its induced hyperplane on the nonsingular quotient is
tangent to Q_i. No other parameter can have corank two. Treat B_b as a
homogeneous binary form, including the root at infinity. Then the exact
rank of restriction of primitive cohomology on X is

    rank(primitive -> H^(2p)(D_b)) = |J(b)| + [B_b is a square].     (5)

For the upper bound repeat the incidence argument of section 4. There
are two inherited lines in H_(2p+2) of the pencil incidence. On its
smooth parameter open the only extra term has dimension one for a split
orientation cover, zero otherwise. Each corank-one fiber has zero extra
terms. Each corank-two fiber has one extra term in this degree (vertex
dimension one, quotient a smooth quadric of dimension 2p-2, cone fiber
index 2+(p-1)=p+1). Localization makes the sum of these dimensions an
upper bound. By (1) of the companion incidence note one inherited line
is contributed by the ambient of the pencil; H_(2p)(D_b) has at most
one inherited line plus these extra terms. The inherited line on D_b
maps to h^p on X. This bounds the rank of the primitive restriction
by the right side of (5), using homology/cohomology duality over Q.
For the lower bound, at each i in J the two ruling pullbacks in the
tangent cone supply delta_i, independent vectors supported on D_b.
If B_b is square, take g with B_b=g^2 and choose signs on all nonzero
b_i by interpolation, arbitrarily on the others. The resulting translate
of P lies on D_b. Its primitive projection has a nonzero component in
EVERY delta_i direction by section 2. Each i in J accounts for a root
of multiplicity at least two (a matrix of corank two has determinant
vanishing to order at least two along any pencil). Thus |J|<=p+1<L,
and the plane gives one additional independent functional. This proves (5).

In particular a single degree-one cut detects at most p+2 of the L
primitive directions. To attain the bound choose any set J of p+1 indices
and take g(t)=product_(i in J)(t-a_i), B_b=g^2, b_i=w_i g(a_i).
Corank is exactly two at those p+1 parameters and nowhere else:
at each zero derivative and b_i=0 the tangency criterion above applies.
Each zero is exactly double, which gives two transverse lifts as in
section 3. The resulting divisor is integral with 2(p+1) ordinary
nodes. A common point singular for two different parameters would
annihilate both restricted differentials, excluded by smoothness of X.
Because the node set includes a complete pair from one double-cover
projection, the sections vanishing to order 2k at every node form a
subspace of the one-dimensional space computed in section 3. The k-th
power of the actual divisor is in it, so Z_S=D_b again.

Finally take two disjoint sets J_1,J_2 of p+1 indices. They cover all
but one of the L=2p+3 indices. The two cut images together contain
delta_i for every covered i and the primitive projection of a plane with
nonzero coordinate in the last direction. Hence the combined restriction

    P_X -> H^(2p)(Z_(S1),Q) + H^(2p)(Z_(S2),Q)

is injective (the plus denotes a direct sum of targets). Exactly TWO
integral hyperplane cuts are necessary and sufficient for simultaneous
primitive detection on every member of this family. The two-node result
instead minimizes nodes for detecting a single prescribed target.
