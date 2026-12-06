# Minimal singular locus: global defect, orientation, and the ample blowup barrier

Checkpoint: 64bc0ae0af85fb85e76353708440f53ec5e4b8e6.
Target unchanged: original GSTHypothesis on independently canonical Hodge data.
This is a source-existence investigation, not a proof of that universal target.

Let X be smooth connected projective over C of dimension n, h very ample,
2 <= p <= n/2, r=n-2p, d=n-1, k=d+1+r, l=d-1-r=2p-2.
Take alpha=h^r gamma with gamma rational primitive Hodge, hence h alpha=0.
An integral normal D in |m h| is a detecting section when i^*alpha != 0.
Use the exact cut criterion in singular-hyperplane-universal-source.md.

## 1. At the minimal singular dimension there is a finite global defect budget

Assume dim Sing(D)=r. With the perverse notation of the previous note,
K=ker(Q_D[d] -> IC_D) is supported in dimension r. Its proper
hypercohomology vanishes outside [-r,r]. The exact triangle yields
H^k(D) = IH^k(D) canonically (both adjacent K terms vanish), and

    0 -> H^l(D) -> IH^l(D) -> H^{-r}(D,K) -> H^{l+1}(D).

(The left adjacent degree is -r-1.) Thus define the actual global defect
G_D=IH^l(D)/im H^l(D); it injects into H^{-r}(D,K) with image equal
to the kernel of the indicated connecting map.

By weak Lefschetz H^l(D) comes from X. Intersection Poincare duality
identifies IH^k(D) with the dual of IH^l(D). For alpha above, the period
on the inherited image is zero: integral_X alpha beta [D]=0.
Therefore restriction of alpha factors as a functional on G_D:

    rho_D: P -> G_D^*,  rho_D(alpha)([z])= <i^*alpha,z>_IH

where P=h^r PrimHdg^p(X). Its kernel equals that of i^* on P since
the IH pairing is perfect and the comparison in degree k is an isomorphism.
In particular

    rank(i^*|P)=rank rho_D <= dim G_D <= dim H^{-r}(D,K).

This is a precise rank bound, not just a bound on the singular dimension.
If the connecting map is injective then D detects no primitive class,
irrespective of the number of nodes. This upgrades the GST invariant-channel
test to a global perverse-defect test. Do not substitute local generators
of K for global elements of G_D.

## 2. Transverse nodes: orientation is necessary, not sufficient

Assume the singular locus is a disjoint union of smooth connected compact
S_j of dimension r and locally along each there is a transverse ordinary
double point of dimension 2p-1, with no further singular strata.
The reduced transverse link has its first nonzero defect in degree 2p-2,
of rank one over Q: the cone over the smooth quadric Q^{2p-2} has one
extra middle ruling difference modulo the hyperplane powers. This follows
from the Gysin sequence of the circle bundle of O(-1) on the quadric.
Consequently K is the direct sum of rank-one local systems L_j[r]
on the closed S_j; the natural orthogonal monodromy acts on their
ruling-difference lines by its sign (interchanging the two rulings).
This is not the entire middle cohomology of the quadric.

Hence H^{-r}(D,K)=direct sum H^0(S_j,L_j).
On a connected S_j a nontrivial sign monodromy forces every flat section
to vanish over Q. A trivial sign character contributes one dimension.
Thus the number of orientation-trivial components bounds rank(i^*|P).
Global defect may be strictly smaller: the connecting map in section 1
still has to kill the local invariant. In particular a single oriented
node can be invisible.

There is a geometric restriction on manufacturing such a stratum.
For a smooth S of codimension 2p in X and D in |m h| containing S
with multiplicity two and everywhere nondegenerate normal Hessian,
the leading term is a nondegenerate quadratic form on N=N_{S/X}
valued in M=O_X(mh)|S. It induces N ~= N^vee tensor M, so

    (det N)^2 ~= M^{2p},
    A=det N tensor M^{-p},  A^2 ~= O_S,
    c1(N)=p m h|S in H^2(S,Q).

The square-trivialized determinant line records the ruling orientation
(double cover); choosing a square root of the determinant of the normal
quadratic form is the local orientation. This description does not assert
that every square-trivial line has a global oriented ruling cycle.
For positive-dimensional S, intersecting with h^{r-1} gives
m = integral_S c1(N) h^{r-1} / (p integral_S h^r).
Thus fixed S cannot carry everywhere transverse nodes for arbitrarily
large m. This supplies a cheap exact test of proposed high-degree lifts.

## 3. Fixed-center high-degree construction cannot create an unknown source

Let S be any smooth closed center of complex codimension c>p, pi:B->X
its blowup, E exceptional. Let D in |m h| have multiplicity a along S,
and suppose its strict transform T in |m pi^*h-aE| is smooth and ample.
Write f=pi|T. Since l=2p-2<n-1, weak Lefschetz gives
H^l(T)=restriction H^l(B). By the blowup formula, H^l(B) is generated
by pi^*H^l(X) and j_*(xi^{t-1} q^* b) for 1<=t<=c-1,
b in H^{l-2t}(S), where j:E->B, q:E->S, xi=c1(O_E(1)).
Since b has nonnegative degree, t<=p-1.

For all beta in H^l(B),

    integral_T f^*alpha beta|T
      = integral_B pi^*alpha beta (m pi^*h-aE).

For inherited beta, the m term vanishes by h alpha=0; the E term
pushes to zero since c>1. For an exceptional beta, multiplication
by pi^*h or E leaves powers of xi at most t<=p-1<c-1.
The projective bundle pushforward along q (fiber P^{c-1}) is zero.
Hence all these periods vanish, and Poincare duality on smooth T gives
f^*alpha=0. The top-weight comparison of the original note then gives
i^*alpha=0. No inverse Lefschetz standard conjecture is used.

For fixed S and fixed a>0, m pi^*h-aE is ample and globally generated
for all sufficiently large m (relative ampleness; relative generation
of O(-aE) and Serre twisting). A general corresponding hypersurface
has smooth strict transform by Bertini. Thus the ordinary fixed-center
high-degree construction is a dead end for a new primitive source.
In particular taking a general high-degree hyperplane double at a fixed
point of a middle-dimensional X produces an oriented ordinary node
but zero global defect: the strict transform is smooth ample, and can
have no primitive detection.

This does NOT rule out variable-center or nonample strict transforms.
It rules out treating an arbitrary prescribed oriented singularity
and high degree as sufficient. Locally ruling difference classes
supported only in the exceptional fibers cannot solve the problem either:
a codimension-(p-1) cycle of T has dimension n-p; any cycle supported over
S of dimension r=n-2p pushes to zero on X because r<n-p.

## 4. Sharp examples necessarily leave the ample chamber

In the earlier sharp example X=P^p x P^{n-p}, Z={point} x P^{n-p},
D has bidegree (m,m) and singular locus S cut on Z by p degree-m
forms. The normal bundle of S in X splits as
O_S^p plus O_S(m)^p; the determinant satisfies section 2.
Inside Z choose a curve C cut by p-1 of the forms and r=n-2p
general linear forms; its normalization is smooth for general data.
Then deg_h C=m^{p-1}, and length(C intersect S)=m^p, since the
last defining form cuts it transversally. On Bl_S X its strict
transform C' has E.C'=m^p and pi^*h.C'=m^{p-1}. Therefore

    (m pi^*h-2E).C' = m^p-2m^p = -m^p <0.

The detecting example is not merely nonample but nonnef on the blowup.
This explains why the fixed-center high-degree barrier does not
contradict sharpness. The curve here is supplied by the known source Z;
it is not constructed from an arbitrary unknown primitive direction.

## 5. Exact test for continuation

For an unknown alpha one must produce a genuine cut D with nonzero
rho_D(alpha). Minimal dimension and orientation alone do not suffice.
The required new global relation lies in the kernel of
H^{-r}(D,K)->H^{l+1}(D) and must pair nontrivially with alpha.
The nonample chamber may allow it, but no construction for arbitrary
X and alpha follows from these necessary conditions.

The active GST compiler stays unchanged. The classical geometry
above uses weak Lefschetz, the smooth blowup formula, projective bundle
pushforward, perverse comparison and duality, and the elementary
normal Hessian identity. Its linear-algebra defect rank and sign
tests are formalized as diagnostics in GSTSpecialCutDefectBudget.lean.
Geometric hypotheses are not silently converted into Lean theorems.

Routes executed: minimal-stratum global exact sequence (rank bound);
normal-Hessian construction (degree and orientation obstruction);
fixed-center blowup (vanishing and sharp nonnef boundary).
The universal source construction is still open.

## 6. Stronger obstruction: semiample strict transforms and map defect

This extends section 3 beyond ampleness. Suppose the strict transform T is
smooth and its divisor line bundle is semiample. Taking a basepoint-free
power yields a projective map g:B->Y, where Y is the image; the divisor
T need not itself be a hyperplane pullback for that power, but a positive
multiple a'T is the pullback of a hyperplane H_Y (take the section
defining T raised to the same power). Thus B minus T maps properly
to the affine Y minus H_Y. Define the semismall defect

    delta(g)=max_{t>=0,Y_t nonempty} (2t+dim Y_t-n),
    Y_t={y : dim g^{-1}(y)>=t}.

The dimension of B is n and Y_t is closed by upper semicontinuity.
For U=B minus T and V=Y minus H_Y, proper base change places the support
of R^j g_* Q on V intersect Y_{ceil(j/2)}, since a complex fiber of
dimension t has no cohomology above degree 2t. A constructible sheaf on
an affine variety with support dimension s has ordinary cohomology
zero above s (Artin affine vanishing, or its perverse form).
Thus each possibly nonzero Leray term H^a(V,R^j g_* Q) has

    a+j <= dim Y_{ceil(j/2)}+j <= n+delta(g).

Hence H^u(U,Q)=0 for u>n+delta(g). Poincare duality on smooth U gives
H_c^v(U,Q)=0 for v<n-delta(g), so the localization sequence gives
H^l(B)->H^l(T) an isomorphism for l<n-delta(g)-1.
In particular if delta(g)<=r=n-2p then l=2p-2 satisfies the strict
inequality. The identical intersection calculation of section 3 gives
f^*alpha=0 whenever the blowup center has codimension c>p.

Therefore a detecting semiample strict transform must have
delta(g)>=r+1. In particular semismall maps (delta=0) do not work,
including birational morphisms with small fibers satisfying the
semismall dimension inequality. If all fibers have dimension <=q,
then dim Y_t<=n-t, so delta(g)<=q; detecting then requires some
fiber of dimension at least r+1.

This is a sufficient vanishing criterion even when the divisor
is not ample. It does not assert every nonsemiample strict transform
has nonzero defect. The needed geometric mechanism must violate the
bound or leave the semiample chamber. The sharp example of section 4
does the latter, since negative curve degree precludes nefness.

A useful contrast: local transverse singularity dimension r and
semiample contraction defect >=r+1 are DIFFERENT numerical constraints.
They come from different maps (D->X versus B->Y) and neither implies
an actual nonzero primitive Hodge period.
