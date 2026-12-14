# GST original-geometry subspace Sigma_X, native cardinal D-fold

Checkpoint: 4c1eb199a3fe49719d28aa49ffde8255829d0daa.
The owner requested an actual subspace of GST whose geometry is the
unchanged X, rather than applying an abstract carrier construction
directly to X. This construction supplies that subspace for every
smooth projective X over C, its actual geometric matrix operators,
and a single unified finite-fold equation on its original-X slots.
It does not install algebraicity of the original Hodge sector
as part of its definition.

## 1. The geometric subspace, before choosing a Hodge class

Fix the original smooth connected projective variety X, n=dim X.
For every m>=1 set
    E_m=O_X^m + T_X, F_m=O_X^m + Omega^1_X, r_m=m+n.
Use the convention P(E) parametrizes lines in E and its hyperplane
class is c_1(O(1)). Define the actual smooth projective carrier
    Y_m=P_X(E_m) x_X P_X(F_m),    pi_m:Y_m -> X.
The first trivial line in each bundle gives a closed section
s_m:X->Y_m. Adding one trivial summand gives compatible closed
embeddings Y_m->Y_(m+1). The section is the SAME X at every level.
The construction depends on the original tangent and cotangent
bundles, not only on the dimension or an abstract copy of Hodge
space. In a particular X the projective bundles may happen to be
trivial; the construction does not require that.

Define Sigma_X as this rooted increasing ind-system, with
additional finite cross-chart algebraic correspondences specified
below. Its geometric points at finite observations lie in actual
schemes, with their scheme stalks; its physical GST sector is
the finite-support program graph on those observations. The root
is embedded by the compatible sections. This is an ind-system,
NOT an assertion that the union is a finite-type smooth projective
scheme or that it has an ordinary infinite-dimensional Chow ring.

The underlying GST ontology is the owner's General Space; the
finite chart Y_m has observed dimension n+2(r_m-1), and there is
no dimensional bound on the tower. The scheme observation and
the operational state graph are separate: the edges we construct
are actual algebraic correspondences on finite charts, not
necessarily maps on their points. The owner's finite-support
Sigma reserve labels actual cycle letters and is not a fictitious
inverse image of an arbitrary target.

## 2. Exact geometric ports, including all Chern corrections

Fix m and abbreviate r=r_m, pi=pi_m, xi and eta the hyperplane
classes of the two relative projective bundles. The projective
bundle theorem on Chow and Betti cohomology gives the additive
decompositions
    CH^k(Y_m)_Q = direct sum_(0<=a,b<r) xi^a eta^b pi^*CH^(k-a-b)(X)_Q
and the same Hodge-type decomposition for rational (k,k) Hodge
classes. To use it as an actual correspondence we need the exact
readback, including the base Chern classes.

For a rank-r bundle E with hyperplane class h define
    d_i(E,h)=sum_(l=0)^(r-1-i) c_l(E) h^(r-1-i-l).
Then for 0<=i,j<r
    p_*(d_i(E,h) h^j)=delta_ij.                  (1)
Indeed p_* h^(r-1+k)=s_k(E) for k>=0, is zero for lower
nonnegative powers, and c(E)s(E)=1. If j<i every exponent is
below r-1. If j>=i the nonzero terms sum to the coefficient
of degree j-i of c(E)s(E). This proves (1) including all twists;
a naive power h^(r-1-i) would not give the result for j>i.

For each port (a,b), define genuine graded cycle operators
    E_ab(z)=xi^a eta^b pi^*z,
    R_ab(w)=pi_*(d_a(E_m,xi)d_b(F_m,eta) w).
Here E_ab raises codimension by a+b and R_ab lowers it by a+b.
Projection formula, fiber-product flat base change, and (1) give
    R_ab E_cd = delta_ac delta_bd id_X.         (2)
This is equality on actual rational Chow groups and on Betti
cohomology. They commute with the cycle-class map. The projective
bundle decomposition says sum E_ab R_ab=id on the entire carrier.
Since a Chow class is represented by a finite rational cycle,
any return here gives an actual cycle on the original X.
Equality of raw cycle presentations before rational equivalence
is not claimed.

In particular at codimension p+r-1 the central anti-diagonal
    E_i=E_(i,r-1-i), R_i=R_(i,r-1-i),  0<=i<r
is an r-port subspace of actual Hodge classes with root value
Hdg^p(X). Its native subspace is the corresponding r copies of
CH^p(X)_Q. Every other (a,b) is killed by all its reads (2).
Write E(x)=sum_i E_i x_i and R(w)=(R_i w)_i.
Then RE=id, and
    cl_Y E_native = E_Betti cl_X^r,
    cl_X^r R_native = R_Betti cl_Y.             (3)
This is an unconditional actual geometric construction, for
arbitrary X and arbitrary p. It does not use a target preimage.
Any desired finite N-shape fits into a chart by choosing m
large enough and assigning its addresses to distinct central
ports; this is an independent geometric realization of those
coordinates, not a claim that the original Hodge rank equals r.

## 3. Cross-chart matrix compilation is algebraic

Let m,l be arbitrary chart levels, M an r_l by r_m rational
matrix, and i,j central ports. Define
    T_M^native = E_l M R_m,  T_M^Betti = E_l M R_m.
The notation means T_M(z)=sum_(j,i) M_ji E_j^l(R_i^m(z)).
These are not postulated maps. Write W=Y_m x_X Y_l, with
q_1,q_2 its projections and iota:W->Y_m x Y_l its closed embedding.
The actual correspondence for its (j,i)-entry is the pushforward
under iota of the product of q_1^* of the dual read class of port i
and q_2^* of the deposit monomial of port j. The correspondence
has codimension n+(r_m-1)+(r_l-1); its action shifts degrees by
r_l-r_m. Flat base change and projection formula give exactly
E_j^l R_i^m. Therefore rational matrix M yields an actual finite
sum of algebraic correspondences, and
    T_N T_M = T_(NM),   R_l T_M = M R_m.        (4)
T_Id=E_m R_m is the projector on the central subspace; it is
not asserted to be the identity on other grades/ports.
The same construction with all (a,b) ports realizes arbitrary
graded scalar blocks, with the indicated degree shifts.

In particular the maps for inclusions of finite address sets
and projections recover the original vector after finite chart
enlargement, independent of m. These are correspondences, not
the raw pushforwards along the closed inclusion Y_m->Y_l.
The latter have different degree shifts and are not conflated.

## 4. Two geometrically defined folds generate the whole central matrix algebra

The two geometric hyperplane multiplications L_xi and L_eta
are actual maps on the full graded carrier. Their wrap equations
are the projective bundle relations
  xi^r+c_1(E_m)xi^(r-1)+...+c_r(E_m)=0,
  eta^r+c_1(F_m)eta^(r-1)+...+c_r(F_m)=0.       (5)
Thus the cross-grade action includes the ACTUAL tangent and
cotangent Chern classes of X, even if the chart coordinates are
described by the owner's cardinal labels.

Define fiber lowering operations by
    Lambda_xi=sum_(a>=1,b) E_(a-1,b) R_ab,
    Lambda_eta=sum_(a,b>=1) E_(a,b-1) R_ab.
They are actual correspondences of degree -1 by the same
fiber-product construction. On the central sector put
    U=L_xi Lambda_eta,   V=L_eta Lambda_xi.
For 0<=i<r, U E_i=E_(i+1) if i<r-1 and zero at i=r-1.
V E_i=E_(i-1) if i>0 and zero at i=0. In particular there
is no spurious wrap in this central sector: at the endpoint
the appropriate lowering annihilates the input before the
multiplication hits the projective bundle relation.

With P=E R the central projector, define B=P-UV restricted
to the central sector (or insert P on both sides on the full
carrier). B is the original zero-port projector. Exactly
    U^a B V^b E_i = delta_bi E_a.              (6)
Hence every scalar matrix M on the cardinal holes is one
finite linear combination of words in these two actual geometric
operators. The abstract shift/window version of (6) is checked
in the Lean module. One can obtain the cyclic shift as the
finite open forward shift plus the boundary matrix unit E_0 R_(r-1);
the earlier prime-power GST jet therefore also has a genuine
original-X realization in Sigma_X.

Let K_kappa be the owner's navigation diagonal, K_kappa E_i=
kappa_i E_i. If one slot k has kappa_k!=0, then for every a,b
    E_a R_b = kappa_k^(-1) (E_a R_k) K_kappa (E_k R_b)  (7)
on the central sector. The word construction (6) realizes all
three matrix units. Thus a single live navigation constant can
be routed to every hole, without assuming an everywhere nonzero
navigation diagonal. This repairs routing only, not the native
birth of a previously unavailable original source.

## 5. Unified equation on the real original-geometry subspace

Use the exact owner's persistent memory equation. Let
sigma be a finite-support rational packet of actual native source
letters, let d be a chosen D-fold type prescribed by the owner's
seven-axis ForwardPath schedule, and let M_d be its cardinal
matrix (chosen by actual operators/word matrices described above).
At a finite chart the native recurrence is
    (sigma,z_(k-1),z_k) -> (sigma,z_k,
       T_(M_d) z_k + z_(k-1) + E_m Birth_d(sigma)).       (8)
The middle/current terms and all deposits are actual Chow cycles
on Y_m. Birth_d reads finite letters in the SAME root cycle module.
If a path changes chart dimension, first transport both memory
vectors by the rectangular correspondence (4) with its chosen
address inclusion or read; the reserve keeps the same labels.
The Betti recurrence is derived from (3), not chosen separately.

Taking actual root reads gives precisely
    R z_(k+1) = M_d R z_k + R z_(k-1) + Birth_d(sigma).
The owner Program state/GraphWave schedule and reachability laws
then apply on the fixed chart and across finite transports.
The full graded version also allows L_xi,L_eta and their curvature
words with (5), routing between actual cohomological grades.
Equations (1)--(8), rather than an informal identification of
Hilbert space with a finite numerical array, are the connection
between the original variety and the GST seven-axis graph, cardinal
packets, N-shape holes, navigation and D-fold memory.

## 6. Source extraction and exact scope

For any actual cycle z on any Y_m, even if z has many other grades
or channels, if the i-th central read of its class is alpha, the
actual original representative is R_i z. It suffices that its
read is a nonzero rational multiple of alpha, after rescaling.
No source on the whole auxiliary chart is needed.

There is also an exact source test:
    E_m(x_0,...,x_(r-1)) is algebraic
    iff every x_i is algebraic on the original X.          (9)
The forward implication reads the actual cycle; the converse
deposits its componentwise representatives. This holds for sums
in mixed charts after compatible read/transport. It is a proof
that this original-geometry subspace has not silently assumed
the target theorem; its native output still needs an actual
source-producing geometric operation beyond a coordinate word.

The projective-bundle factor itself has actual defect polynomial
    D_Y_m(t)=(1+t+...+t^(r-1))^2 D_X(t).
Thus projective chamber modifications of only these slot fibers
cannot annihilate an unknown original residual by unequal counting.
The purpose of Sigma_X is to give the precise geometric domain,
joint operator equation, and read maps for the next source-producing
operation, not to declare the universal GST hypothesis proved.

## 7. A single fold generates every existing native grade in one chart

Fix a natural number B>0 bounding the sizes of finite lists of
root cycles in all the grades p=0,...,n. Take r=n+B+1 and
assign the j-th member of grade p to the address
    (a,b)=(j,n+B-p-j),  0<=j<B.
These addresses belong to the r-by-r chart, are distinct for
distinct (p,j), and satisfy p+a+b=r-1. Thus ALL these cycles
have the same codimension r-1 on Y_m, including root grades
0 and n. Deposit their sum Z there. Give the occupied addresses
distinct rational eigenvalues lambda_(p,j); an algebraic diagonal
fold is the sum of the corresponding E_ab R_ab with those scalars.
Powers of this ONE fold on this ONE actual cycle have coefficients
lambda_(p,j)^k on the deposited letters. Invert the finite
Vandermonde matrix to isolate every deposited cycle and apply its
grade-correct read. No independence of the original letters is
required. The Lean fold_packet_atom theorem checks this extraction
even for linearly dependent source letters. By finite-dimensional
Hodge theory, the image of the cycle class map has a basis of
actual cycles in each grade, and each basis can be included in this
single packet. Thus the whole multigraded *existing native image*
can be kept as a single geometric reserve with a single fold.
This construction selects a basis of the image, not of all
Hodge classes; no unknown source is inserted into the reserve.
