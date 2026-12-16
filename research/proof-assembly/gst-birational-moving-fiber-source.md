# GST birational moving-fiber source law

Base 7473e2f7824f6e8dd44e2a0937b6df8e1e4f31a6.
Target remains the original canonical universal GSTHypothesis.
This is a positive geometric construction on arbitrary X from
ANY existing algebraic detecting source, not only a smooth center
or divisor. It removes the need for a finite cover in the
lower-dimensional source law: a birational modification suffices.

Let X be smooth connected projective of dimension 2p, p>=2,
with a fixed very ample H. Let alpha be a rational primitive
middle Hodge class. Write A_p for the Q-span of canonical
classes of actual algebraic cycles of codimension p.

## 1. Extract one globally generated Chern source

The earlier strict converse and smooth determinantal source
theorems (universal-strict-converse.md and
smooth-determinantal-nodal-completion.md) prove that the c_p(E)
of globally generated algebraic vector bundles E span A_p.
This follows from the leading Chern character of a locally free
resolution of each structure sheaf, interpolation in large
ample twists and the number of direct summands, and the
Newton identities. In particular if alpha has any nonzero
period on A_p, some such actual bundle satisfies

    int_X alpha c_p(E) != 0.

Add trivial summands if necessary so rank E=r>=p.
In fact a uniform rank reduction is available even on X:
if r>2p, take r-2p general global sections. Their first
dependence stratum has expected codimension 2p+1, greater
than dim X, by global generation and generic rank-stratum
transversality. They define an everywhere trivial subbundle.
The globally generated quotient has rank 2p and the same
total Chern class. Padding by trivial summands handles
r<2p. Thus r=2p suffices for every algebraic probe.

## 2. Stronger birational reduction to rank p, WITH equality in Chow

Choose r-p general sections of a globally generated E of
rank r>=p. On a dense open U they are independent; the
rank-drop locus Z=X minus U has codimension at least p+1,
by the same global-generation transversality (the first
drop condition for an r by (r-p) matrix has codimension
r-(r-p)+1=p+1). In particular dim Z<=p-1. When r=p
take U=X and no sections.

These sections define on U a morphism to the relative
Grassmannian of (r-p)-dimensional subspaces of E. Take
its graph closure over X and a smooth projective resolution
pi:B->X that is an isomorphism over U; this is possible
by resolution of singularities in characteristic zero,
since the graph is already smooth on U. Pull back the
tautological exact sequence to B:

    0 -> K -> pi^*E -> Q -> 0,       rank Q=p.

Q is globally generated, as a quotient of the pullback
of the globally generated E. Over U, K is exactly the
trivial subbundle supplied by the chosen sections, so

    c_p(Q)|U = c_p(E)|U       in CH^p(U).

Consider the class pi_*(c_p(Q) cap [B])-c_p(E) cap [X]
in CH_p(X). On U it is zero because pi is an isomorphism
there. Localization of Chow groups says it comes from
CH_p(Z), which is zero since dim Z<p. Therefore we have

    pi_*(c_p(Q) cap [B]) = c_p(E) cap [X]      in CH_p(X).

This is equality of ACTUAL Chow classes, not merely a
Betti period. It is independent of how exceptional
components of the graph resolution behave; the strict
dimension bound on their image eliminates their
p-dimensional pushforwards. In particular

    int_B pi^*alpha c_p(Q) = int_X alpha c_p(E) != 0

for the target probe of section 1.

## 3. A rank-p bundle realizes its top Chern source as a moving fiber

Let B be smooth connected projective of dimension 2p and Q
a globally generated rank-p bundle with c_p(Q) nonzero in
cohomology. Choose p+1 general sections s_0,...,s_p of Q.
On B times P^p with homogeneous coordinates [y_0:...:y_p],
let B' be the zero locus of the universal section

    sum_j y_j s_j in H^0(B times P^p, Q box O(1)).

The product bundle is globally generated, and its space
of sections is exactly the space of these ordered tuples.
A general section is transverse to the zero section, so
B' is smooth of dimension 2p (the total space has dimension
3p and the bundle rank is p). It is nonempty: over every
x in B the linear map C^(p+1)->Q_x has nonzero kernel.
Over a nonempty open of B this map has full rank p,
since its evaluation at any fixed tested x is unrestricted.
There the kernel is one-dimensional and B' is the graph
of the rational map to P^p determined by that kernel line.

There is no extra disconnected vertical component.
Indeed B' is a regular zero locus, and the Koszul resolution
of O_(B') involves, in degree -j, the bundle
Lambda^j Q^* box O(-j), 1<=j<=p. On P^p each
O(-j) for 1<=j<=p is acyclic in every coherent
cohomology degree. Kunneth therefore makes every nonzero
Koszul term acyclic. Its hypercohomology gives

    H^0(B',O)=H^0(B times P^p,O)=C.

Thus B' is connected, and since smooth it is integral.
The first projection pi':B'->B is proper birational.

The second projection f:B'->P^p is dominant (indeed
surjective). For each [y] its fiber is the zero scheme of
the section sum_j y_j s_j of Q on B. Such a section cannot
be nowhere zero if c_p(Q)!=0: a nowhere-zero section
would split off a trivial line subbundle and its rank
p-1 quotient would have zero p-th Chern class.
Consequently every fiber is nonempty. Generic smoothness,
applied to the dominant map from smooth B', makes general
fibers smooth of dimension p. Choose such a fiber F.
By the defining regular section on B its fundamental
cycle is exactly c_p(Q) cap [B] under pi'. Thus, on the
original X, the proper pushforward of the actual moving
fiber has Chow class

    (pi pi')_*[F] = pi_*(c_p(Q) cap [B])
                 = c_p(E) cap [X].

This proves that EVERY globally generated Chern probe
which is nonzero in cohomology is represented by a
general moving fiber of a morphism f:B'->P^p on a smooth
birational modification of X. Via the birational maps
this is the closure class (with proper pushforward
multiplicity) of the general fiber of a dominant rational
map X dashrightarrow P^p. We keep the actual proper
pushforward convention to cover any components contracted
by the modification; such components push to zero when
their image has dimension less than p. No assumption
about flatness at special parameter values is required.

## 4. Exact equivalence for the target-sensitive source

For arbitrary X and alpha as above, the following three
conditions are equivalent:

(A) some actual rational codimension-p algebraic cycle
    Z has int_X alpha cl(Z)!=0;

(B) some dominant rational map X dashrightarrow P^p,
    resolved by a smooth projective birational modification
    mu:M->X and f:M->P^p, satisfies

        f_*mu^*alpha != 0 in H^0(P^p,Q);

(C) such a rational map is obtained by the globally generated
    rank-p kernel incidence of sections 1-3.

(A) gives a nonzero globally generated Chern probe by
section 1, then sections 2-3 construct (C). For its
general smooth fiber F, Gysin and Chow comparison give

    f_*mu^*alpha
      = int_F mu^*alpha
      = int_X alpha c_p(E) != 0.

(C) implies (B). Conversely a smooth general fiber of the
resolved map in (B) is an actual p-dimensional projective
cycle. Its proper pushforward to X has that nonzero period
by the projection formula, proving (A). This converse uses
no lower-codimension Hodge assumption.

In particular primitive algebraic source existence is
equivalent to target-sensitive moving-fiber existence on
a rational map to P^p, even on the ORIGINAL birational
class of X. It is not necessary to assume a new cycle
operator, create a finite cover of X, or prove that the
whole primitive cohomology class is an algebraic Chern
class merely to state the geometry. This is an actual
source construction when a probe is known, and an exact
alternative geometric target when it is not known.

## 5. Contrast: a generic linear rational projection cannot do this

If X is embedded by H and f is given by p+1 general
sections of O_X(mH), its general fiber is the smooth
complete intersection of p independent combinations
of those sections. The base locus has codimension p+1,
so there is no p-dimensional fixed base component.
The proper pushforward of the generic fiber class is
m^p h^p. Its primitive alpha-period is zero.
This does not contradict the foregoing theorem: the
kernel incidence is made from an actual vector bundle
and an earlier Grassmannian resolution, not a generic
linear projection with a small base locus. Writing an
arbitrary rational map as a tuple of scalar sections
may introduce excess base-locus contributions, and those
are exactly what can change its moving-fiber class.

This is the precise nontrivial construction required of
a successful moving-fiber proof: build a dominant rational
map with an alpha-sensitive moving-fiber class rather
than the inherited complete-intersection class. All the
rank reduction, graph resolution, generic fiber smoothness,
and exact Chow return have now been proved. The existence
of a target-sensitive map for every rational primitive
Hodge alpha, including the residual annihilator of A_p,
is not established by this theorem. The equivalence
shows why postulating such maps with nonzero periods
would amount to assuming source existence itself.
The strict GST compiler and the original modus ponens
are unchanged.

## 6. Direct scalar formula on the original X (maximal-minor rational map)

The birational construction above has an especially concrete
expression in terms of actual sections of det E on X.
In addition to the r-p general sections s_i used there,
choose p+1 general sections t_0,...,t_p of E. Form the
r by (r+1) evaluation matrix of the whole tuple
(s_1,...,s_(r-p),t_0,...,t_p). On the dense open where
it has rank r and the first r-p columns are independent,
its kernel has dimension one. The t-coordinates of the
kernel vector are not all zero, and are exactly the
signed maximal minors removing the corresponding t_j
column. These p+1 minors are genuine global sections of
det E. They define a rational map

    F_E:X dashrightarrow P^p,   x -> [Delta_0(x):...:Delta_p(x)].

The signs are the usual cofactor signs of the full matrix.
For fixed y in P^p, on the open where the map is defined
this is equivalent to the rank drop of the r by (r-p+1)
matrix consisting of the s_i and sum_j y_j t_j: over the
independent s-packet it says the latter section belongs
to their span. We show that the closure of a general fiber
is the whole codimension-p degeneracy cycle and not a
smaller portion selected by the rational map.

For fixed y, evaluation of the relevant tuple is unrestricted
by global generation. The first rank-drop stratum has
codimension p, and the next has codimension 2(p+1)>2p.
Hence for general choices the degeneracy locus Z_y is
smooth of expected dimension p (and nonempty whenever
c_p(E) is nonzero). Thom-Porteous gives [Z_y]=c_p(E).
The rank-drop locus of the first s-packet has dimension
<=p-1 by section 2. On its complement take the quotient
by the s-packet, so the remaining t-map is p by (p+1).
Choose a basis in the t-parameter space with y as first
basis vector. Killing y is p independent equations;
failure of the remaining p by p matrix to have rank p
is one additional determinantal equation. Thus the locus
in Z_y where the full original matrix has rank <r
AND the s-packet is independent has expected codimension
at least p+1 in X by the same independent evaluation
and parameter-transversality argument. It too has
 dimension <=p-1 for general tuple and general y.
These fixed-y open genericity statements are uniform for
general y by considering the incidence over the irreducible
parameter space of tuples times P^p (the change of basis
in the t-coordinates is transitive on P^p); the usual
fiber dimension theorem yields a dense open of tuples
with the required conditions for general y.

Therefore every p-dimensional component of Z_y meets
the rank-full rational-map locus densely, and the fiber
closure is Z_y as a cycle, with multiplicity one on each
component because the generic degeneracy is transverse.
In particular F_E is dominant whenever c_p(E)!=0, and
for a general y its fiber closure is an actual smooth
codimension-p subvariety (possibly disconnected) of X,
with class c_p(E). This gives a direct geometric moving
source formula on X, while sections 2-3 supply a smooth
birational resolution whose Chow return is exact.

The result is thus stronger than generic existence of
an abstract family: every algebraic detecting direction
has a witness among explicit determinant rational maps
of a globally generated bundle of rank at most 2p, using
exactly p+1 cofactor sections of its determinant line.
The role of the nontrivial bundle is essential; replacing
it by a trivial bundle or an arbitrary tuple of scalar
sections gives the inherited zero-period complete
intersection of section 5.

Exact Wolfram cofactor check with rank-four 4 by 5 matrix gave kernel coordinates (17,8,24,15,-22), t-map output (24,15,-22), and exact zero under the original matrix. This is only a linear fixture; the geometric result follows from the global-generation and transversality proof.

## 7. Exact base-ideal power formula in one fixed ample linear system

The moving-fiber route also has a direct description using only
scalar sections of O_X(mH), without introducing a vector bundle
in the target statement. Let a dominant rational map F:X dashrightarrow
P^p be represented by p+1 sections of O_X(mH), with their common
base ideal I. Any rational map admits such a presentation for
some m: clear denominators to get sections of a line bundle,
then multiply all by one nonzero section of its inverse
twisted by sufficiently large mH. Common fixed factors are
allowed and do not change the map.

Take a projective smooth resolution mu:M->X of the blowup of
I, with I O_M=O_M(-E) for the resulting effective Cartier
exceptional/fixed divisor E. The same tuple of sections now
generates the line bundle L=m mu^*H-E, and defines a morphism
f:M->P^p with f^*O(1)=L. Let W be its smooth general fiber.
The canonical class of the pushforward of W to X is

    cl(mu_*[W]) = mu_* (m mu^*h-[E])^p.

By the binomial expansion and projection formula, for a
primitive middle alpha (h alpha=0) every term involving a
positive power of h vanishes on pairing. Consequently

    int_X alpha cl(mu_*[W])
       = (-1)^p int_X alpha mu_*[E]^p.

The quantity on the right is independent of the chosen smooth
resolution because the left is the canonical general moving
fiber period. This identifies the exact base-ideal power
required to achieve a non-Lefschetz primitive direction.
It also explains why maps whose base supports have dimension
less than p cannot detect anything: E^p cap[M] is a
p-dimensional cycle supported over the base, so its pushforward
is zero when every base component has dimension <p.

There is a particularly simple positive construction from
ANY existing integral codimension-p source Z subset X,
even singular. Let I=I_Z be its reduced ideal, blow it up,
and resolve as above. Over the generic smooth point of Z,
the blowup is the ordinary smooth-center blowup, and the
exceptional divisor has fiber P^(p-1) with normal O(-1).
It follows that

    mu_* ([E]^p cap[M]) = (-1)^(p-1) [Z] in CH_p(X).

Indeed the left is supported over Z, so its p-dimensional
pushforward has only the coefficient of [Z]; the coefficient
is obtained by the generic fiber integral of
c1(O(E)|_(P^(p-1)))^(p-1)=(-1)^(p-1).
Modifications over a proper closed subset of Z have images
of dimension <p and contribute no p-dimensional pushforward.
Equivalently this is the leading component of the Segre
class of the reduced ideal. The resolution may be taken
an isomorphism where the blowup is already smooth.

For sufficiently large m the pullback of I_Z(mH) is the
globally generated line bundle L on the blowup, and it is
ample there because O(-E) is relatively ample and mH is
sufficiently positive (on the smooth resolution the
pullback may only be semiample). Its map has image
dimension 2p; taking p+1 general sections yields a dominant
rational map to P^p. Alternatively, the general p-fold
intersection has nonzero class by ampleness on the blowup
and hence meets the complement of the fixed exceptional
locus generically. Resolve the additional base ideal of
these p+1 sections if needed. The additional fixed locus on
the blowup has codimension p+1 by genericity and
basepoint-free transversality in its smooth locus;
the map of the blowup defined by the generated subsystem
is finite because L is ample, so the inverse image of a
general codimension-(p+1) linear subspace has dimension
at most p-1. Use the intersection cycle on the blowup
directly: the p independent combinations of the tuple are
general divisors and no p-dimensional component is
supported in their common base locus or exceptional divisor.
Resolution components over the nongeneric part of Z have
image dimension less than p and contribute zero on X.
The proper push of their general moving intersection is

    m^p h^p - [Z]       in CH_p(X),

because mu_* E^j=0 for j<p by the support dimension
bound, and mu_* E^p has the coefficient just computed.
Thus every primitive alpha has the exact period

    int_X alpha cl(general fiber) = - int_X alpha cl(Z).

The argument is an even more elementary route to (A)->(B)
of section 4: select any integral component of an actual
rational source with nonzero period and use its ideal.
The vector-bundle route of sections 1-6 is stronger in the
separate sense that it represents the Chern probe itself
with no ample shift or negative sign.

In particular the source can be stated either by a
primitive detecting nodal cut, by an actual algebraic
cycle, by a target-sensitive determinant rational map,
or by a special ample linear system whose base-ideal
top power has nonzero primitive evaluation. These are
not independent hypotheses. The positive constructions
prove actual return maps for each; the existence for
an arbitrary unknown rational Hodge direction remains
the mathematical source problem.

## 8. One fixed-degree scalar parameter space spans the entire actual algebraic source image

For fixed m, consider all dominant rational maps to P^p
represented by p+1 sections of O_X(mH), and the canonical
classes of their general moving fibers (properly pushed
to X). Denote the rational span of these classes by M_m.
Every such class is an actual algebraic class, so M_m<=A_p.
The spans are nondecreasing with m: multiply the whole tuple
by any nonzero section of kH to raise m to m+k without
changing the rational map.

Sections 1-6 show every globally generated Chern probe
with nonzero class belongs to M_m for some m: represent
the determinant map by sections of mH by a common factor.
Since these Chern classes span A_p, and A_p is finite
dimensional, choose finitely many such maps with classes
spanning A_p. Raise all their degrees to one common m,
and for every larger m as well. We obtain

    M_m=A_p for every sufficiently large m.

This is an equality of the ENTIRE algebraic class subspace,
not just its primitive projection. No Hodge conjecture
is used in the proof, and the degree threshold may depend
on the unknown algebraic classes of X. The construction in
section 7 similarly gives the equality of the primitive
projections directly from integral cycles and ample shifts.

There are only finitely many distinct Betti moving-fiber
classes at any one fixed m. For a map represented by such
a tuple, choose general p independent linear combinations
of the p+1 sections cutting out a general point in the
target. On the complement of the base locus these form
a proper intersection of codimension p. Inductively
intersect the closures of its successive effective cycles
with the next divisor and discard components supported
entirely in the base. Each new general divisor contains
no remaining component generically since the system is
basepointfree off the base. At each step the total H-degree
of the proper intersection multiplies by m and discarding
effective components cannot increase it. Starting with
[X] gives the uniform degree bound on the moving fiber

    deg_H moving fiber <= m^p deg_H X.

Thus all these effective cycles are among the finitely
many projective Chow parameter spaces of dimensions p
and degrees up to that bound. There are finitely many
connected components in these spaces, and the canonical
Betti cycle class is constant on each connected component
of an algebraic cycle family on fixed projective X.
Consequently the set of classes of those moving fibers
is finite at fixed m. It need not be small or algorithmically
easy to determine which Chow components contain such fibers.

On the rational primitive Hodge space, let R_m be the
rank of the actual period matrix against these finitely
many classes. The rank is monotone and stabilizes exactly
at the algebraic period rank by the span theorem.
After choosing integral lattices and excluding finitely many
bad primes (denominators and nonzero minors), its mod-q
rank equals R_m for every sufficiently large prime.
This provides another exact FIXED-DEGREE finite-rank
target for the universal GST completion, now using only
scalar tuples in a single ample linear system. It does not
allow replacing the actual family of maps by an unrestricted
linear matrix of desired periods, or the finite rank of a
toy model by the actual cohomology rank on X.

In particular full primitive Hodge period rank at some
fixed m on every smooth middle X is equivalent to the
earlier actual-source hypothesis and, via the proved
codimension induction and strict compiler, suffices for
universal GST. The eventual stabilization at the actual
algebraic rank is proved; equality of that rank with the
entire primitive Hodge dimension is the unresolved
Hodge-sensitive existence problem.
