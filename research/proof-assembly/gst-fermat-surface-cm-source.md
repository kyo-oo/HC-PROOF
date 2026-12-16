# H08/H09 — Surface-profile correspondence sources for minimal even atoms

Base: 4f3121ee4444fb9c43689850cbad9764a567f1fd.

The unrestricted target remains GSTHodgeProofSpine.GSTHypothesis.
This note discovers concrete lower-codimension geometric targets for
seven previously uncovered two-prime corrections, including an actual
K3 model and a pure-weight-one fibration construction. It does not
claim the new Hodge correspondences have all been algebraized.

## 1. Exact geometric transport for a tensor of surface characters

Let S=F_d^2 be a smooth complex Fermat surface. For any tuple t
of four nonzero residues summing to 0 mod d, let L_t be its
one-dimensional primitive middle character line over the
cyclotomic coefficient field, and V_t its rational Galois orbit
summand. The character projections and rational orbit sums are
actual algebraic correspondences: finite rational combinations
of coordinate automorphism graphs (individual Fourier projectors
after coefficient extension). Define its Hodge profile

    f_t(u) = (sum_i [u t_i]_d)/d - 2,     u in (Z/d)^*,

where [ ] is the least positive residue. The values -1,0,1
correspond to types (2,0),(1,1),(0,2), respectively, by the
primitive Fermat residue formula.

If f_t=f_s, the tensor L_t tensor L_(-s) has type (2,2)
for every Galois conjugate. It is a weight-four rational Hodge
orbit in H^2(S) tensor H^2(S). In the following assertion
"algebraic line" means membership in the scalar extension of
the rational actual cycle-class span.

**Surface tensor-return theorem.** The tensor line is algebraic
on S x S if and only if the primitive character of the sixfold
F_d^6 with concatenated tuple t + (-s) is algebraic.

Here is the actual geometry, including the Tate factor. Choose
a nonzero residue a from -s. First pad t by (a,-a). Split
the padded tuple into (a,-a,t_j) and the other three entries.
The resolved Shioda product map in gst-fermat-balanced-product-return.md
identifies this line with

    L_(a,-a,t_j,-t_j) tensor L_t

on F_d^2 x F_d^2. The first line is Hodge and algebraic by
Lefschetz (1,1), independently of the type of t. This gives
an actual correspondence to the padded line, and its inverse
on that line by pullback and contraction with the dual surface
class. No use of Hodge type of t itself has been made.

Next split t+(-s) into t with the chosen a appended (five
entries) and the other three entries of -s. Their appended
characters are the padded t and -s. The actual degree-d
resolved product map from F_d^4 x F_d^2 to F_d^6 identifies the
target line with their tensor. The exceptional contribution
is excluded by the two nonzero last-coordinate exponents,
as in the earlier proof. On the product one may use the
original algebraic tensor class, not an algebraic cycle on
each factor individually. The two maps, with the algebraic
surface insertion, return its class with a nonzero factor.
Conversely the actual pullback and surface contraction
recover the original tensor line. All projections are
algebraic correspondences with cyclotomic coefficients;
Galois conjugates give rational cycle-class span membership.

The same reasoning for r=s=1 uses resolved maps to F_d^3
and then F_d^4. Thus two curve triples with equal weight-one
profiles supply an UNCONDITIONAL algebraic concatenated
length-six tuple: the matched tensor is a Hodge divisor on
F_d^1 x F_d^1, so Lefschetz (1,1) applies. The resolved
product formula and exceptional-character exclusion work
for dimension one as well (the center is then a smooth
possibly disconnected zero-dimensional coordinate section).
This is distinct from asserting that every balanced tensor
of four curve factors is algebraic.

## 2. Exact seven new codimension-two target correspondences

For the minimal two-prime atom a0, choose an auxiliary
degree d=k d0. Find surface tuples t,s with equal profiles
such that, in the signed imbalance lattice E_d,

    v(t)-v(s)-k_*v(a0) belongs to R_d,

where R_d is the standard distribution lattice, and k_*
multiplies residues by k. Here no literal scalar multiplication
of the imbalance vector is intended: this is the coordinate
power pullback of the lower tuple.

The criterion is EXACT via mod-2 elimination: both tuples
in the difference are Hodge imbalances, K_d=ker F_d is
saturated and 2K_d<=R_d. If the difference modulo two
lies in R_d modulo two, the lift error is 2y with y in
K_d, hence is integrally in R_d. The actual standard
distribution cycles and integral compiler then give a
geometric return from the surface correspondence to the
minimal atom. The actual finite coordinate-power map
F_d^r -> F_d0^r returns the source to the original
degree. No tensor square root is taken.

The following fixed witnesses pass both the exact
Hodge-profile and full distribution-parity tests.

| d0 | d | t | s | rational Hodge orbit profile counts (-1,0,1) |
|---:|---:|---|---|---|
| 35 | 35 | (1,8,28,33) | (9,17,20,24) | (1,22,1) |
| 44 | 44 | (1,22,24,41) | (7,11,31,39) | (1,18,1) |
| 52 | 52 | (2,3,7,40) | (1,5,9,37) | (2,20,2) |
| 51 | 102 | (3,11,34,54) | (1,7,13,81) | (2,28,2) |
| 55 | 110 | (1,23,93,103) | (1,4,107,108) | (2,36,2) |
| 57 | 114 | (2,11,42,59) | (1,13,14,86) | (2,32,2) |
| 68 | 204 | (11,23,31,139) | (5,29,61,109) | (4,56,4) |

All these characters have full indicated conductor.
The last uses a third nontrivial prime support at degree
204. Its parity difference matches the desired pair atom
alone modulo the FULL distribution space, not merely a
nonzero bit among the three pair bits.

For d35, all 1887 unordered four-entry surface characters
were enumerated. There are 72 unordered opposite-parity
pairs with the same profile: 48 have exactly one (2,0)
embedding, 24 have two. Every such profile has trivial
stabilizer. In particular the two rank-24 Hodge structures
of the fixed witness are of K3 TYPE, not cohomology of
ordinary K3 surfaces: a projective K3 has b2=22 and
transcendental rank at most 21. This rank distinction
prevents invoking the Hodge isometry theorem for K3 surfaces
on the degree-35 pair without an independent geometric
bridge.

The companion Python checker enumerates sorted tuples with
exact packed residue coordinates, uses integer bit
elimination, and replays all seven fixed certificates.
The finite auxiliary search at minimal degrees <=150 and
their doubles found the first six cases (and the already
known algebraic pairs); a further multi-prime auxiliary
search up to degree 360 found the seventh. Other scanned
cases did not yield a certificate within that menu.
The companion search can be extended; none of these
finite exclusions are claims about other source geometry.

## 3. Matching Hodge types and actual correspondences

Let E=Q(zeta_d) and suppose t,s have full conductor.
V_t and V_s are one-dimensional E-vector spaces.
Choose E-linear identifications with E. Equality of their
profiles gives a rational E-linear Hodge isomorphism.
Writing a Q-linear map E->E as a sum of semilinear maps
x |-> c_g g(x), indexed by Gal(E/Q), shows the exact Hodge
restriction: c_g can be nonzero only if g stabilizes the
common profile. Indeed after scalar extension, distinct g
give disjoint matrix-entry positions, and all embeddings
must preserve Hodge type. This proves

    Hom_Hdg(V_t,V_s) ~= direct_sum_(g in Stab f) E g.

For the first six fixed witnesses Stab f is trivial, so
any nonzero Hodge morphism is an isomorphism in the
specified E-alignment. In particular a single nonzero
actual algebraic correspondence between the indicated
projected summands suffices to solve its entire atom.
The Hodge isomorphism is not itself asserted algebraic
solely from this arithmetic computation. We do not
assume that the two polarizations are literally isometric.

At d204, the stabilizer is {1,47,169,191}, of order 4.
The Hodge structure restricts to four copies of a simple
weight-two CM Hodge type of rank 16 with counts (1,14,1).
More precisely let L=E^Stab(f); the profile on L has
trivial stabilizer and V_t=E with inherited type is
isomorphic as a Hodge structure to four copies of L.
The field dimension and profile are both essential.

Moreover multiplying t by 169 permutes its entries
(11 <-> 23, 31 <-> 139); multiplying by 47 or 191
gives s up to a permutation. Thus a nontrivial order-two
semilinear action (169) is an ACTUAL coordinate
automorphism on V_t. The algebra generated by the
algebraic E-action and this involution is

    E crossed_product <169> ~= End_(E^<169>)(E)
                            ~= M_2(E^<169>).

This is the standard finite Galois endomorphism algebra:
the distinct field automorphisms are E-linearly
independent, and the dimensions over the fixed field
agree. It gives actual rational algebraic matrix-unit
operators on the projected cohomology. No rational
Hodge projector outside that realized algebra is inserted.

The desired second order-two semilinear direction,
47 modulo <169>, is not supplied by that particular
automorphism. In the specified t,s alignment the
different Hodge blocks must be distinguished: the
distribution correction test passes for alignment
1 or 169 and fails for alignment 47 or 191. The
coordinate-permutation transport from the t orbit
to the s orbit gives the latter, not the target.
Consequently a nonzero arbitrary map between these
imprimitive Hodge structures is not sufficient without
a check of its actual target component. Realizing
the remaining semilinear direction in the original
motivic endomorphism algebra would supply the
degree-68 atom via section 1.

## 4. An actual K3 model for the first degree-44 factor

There is more geometry here than a bare K3-type rank
analogy. The selected t=(1,22,24,41) factor at d44 is
actually the transcendental Hodge structure of an
explicit elliptic K3 surface, related by algebraic
correspondence.

For any full-conductor tuple on a Fermat surface, the
coordinate-power quotient to the plane sum z_i=0 has
branch lines z_i=0. The intermediate quotient by
the kernel of the tuple character has function field
generated by the corresponding character monomial w
with w^d=product z_i^(t_i) on a projective affine chart.
The character has order d, so this is exactly its
cyclic degree-d quotient, not a merely formal cover.

For the chosen t, set z_3=1, put x=z_1, y=z_2,
u=x+y+1 (absorbing a scalar dth root for the final
minus sign). The quotient equation is

    w^44 = x y^22 u^41.

On its function field put v=w^2/y and T=v/u^2.
Then v^22=x u^41, so x=T^22 u^3, and
y=u-1-T^22 u^3. With W=w/u,

    W^2=T (u-1-T^22 u^3).

Put X=-T^23 u, Y=T^23 W. Direct substitution gives

    Y^2=X^3-T^24 X-T^47.

Finally X=T^12 x', Y=T^18 y' gives

    y'^2=x'^3-x'-T^11.                              (K)

Every substitution is birational on the corresponding
nonempty function-field open, with inverse obtained
from the displayed equalities. Explicitly the rational
map on the Fermat surface is given by the coordinate
power functions x,y,u and the character monomial w as

    T=w^2/(y u^2),   x'=-T^11 u,   y'=T^5 w/u.

It is generically finite of degree 44^2=1936, the
order of the kernel of the original diagonal character.
Resolving its graph gives actual push-pull with that
degree. This is a genuine rational quotient-to-K3
correspondence.

The relatively minimal elliptic surface of (K) over
P^1 has a section, with Weierstrass line O(2). Its
finite discriminant is a nonzero scalar times
4-27 T^22, with 22 simple zeros and nodal fibers.
At infinity t=1/T, the minimal coefficients become
-t^8 and -t; the discriminant has order 2 and the
fiber is type II. The canonical bundle formula gives
K=O (no multiple fibers because of the section), and
the elliptic fibration cohomology gives q=0. It is a
smooth projective K3 after resolving the Weierstrass
model. Its fiber and section give at least two
independent algebraic H^2 classes.

Rational cohomology of a finite topological quotient
equals the invariant subspace. Resolving surface
quotient singularities supplies an actual algebraic
map on this subspace, with exceptional directions
of type (1,1). Resolve the birational map to (K);
blowups add only algebraic H^2. The rank-20
irreducible t orbit, with nonzero (2,0) line and
End_Hdg=E by section 3, injects into the K3
transcendental part and exhausts it by dimension.
These identifications are given by the actual
pullback/pushforward correspondences. Thus the
degree-44 source is reduced to an algebraic
correspondence between T(K) and the rank-20
s orbit of the Fermat surface.

This proves the t-side is an actual K3 motive; it
does NOT prove that the s-side is another actual
K3 motive. The latter cyclic quotient has more
holomorphic two-forms. It is not justified to
apply a theorem about Hodge isometries of two
K3 surfaces to a K3 and an arbitrary summand of
a different surface before proving the required
geometric identification.

## 5. A constant-CM fibration gives actual weight-one presentations

There is an independent constructive route for the s
side, which may be applied to other surface tuples.

Let a full-conductor tuple, after permuting its entries,
be (a,e_y,b,z). As above, its cyclic quotient has
function field w^d=x^a y^e_y u^b, u=x+y+1.
Put c=gcd(e_y,d), m=d/c, e=e_y/c. If gcd(a,c)=1,
choose integers beta,gamma with c gamma=a beta+b
and write

    v=w^m/y^e,   v^c=x^a u^b,
    x=T^c u^beta,    v=T^a u^gamma.

The last change is birational on the torus because
gcd(a,c)=1. The quotient now has a fibration over
the T-line with generic cyclic m-cover

    w^m=T^a u^gamma (u-1-T^c u^beta)^e.              (F)

The deck subgroup mu_m acting on w fixes T and u.
Put L=min(0,1,beta), M=max(0,1,beta). For a general
T the Laurent polynomial has M-L distinct nonzero
roots (characteristic zero, generic discriminant).
The branch exponents are e repeated M-L times,
gamma+e L modulo m at zero, and -gamma-e M modulo
m at infinity; omit zeros. Let b_i be this list,
of length n_b. For each unit j modulo m the
primitive H^1 eigenspace has dimension n_b-2,
and its Hodge dimensions are

    (sum [j b_i]_m / m - 1, n_b-1 - sum [j b_i]_m/m)

up to the consistent exchange of j and -j. This
follows from the cyclic-curve eigendifferential
formula (or the Euler characteristic of the
corresponding eigensheaf on the base P^1).
Nonzero branch residues ensure all primitive
local characters are nontrivial. The two dimensions
are constant throughout the smooth fibration open.

Suppose n_b>2 and for EVERY unit the sum is either
m or (n_b-1)m. Then the primitive abelian factor of
the relative Jacobian of (F) has pure Hodge signature
over Q(zeta_m): each embedding is wholly of one
Hodge type. Its period domain is a point with the
given lattice and polarization. Consequently the
polarized variation is constant locally, and its
monodromy is finite, since it preserves an integral
lattice and the positive definite Hodge metric.
After finite etale base change the polarized
abelian scheme is constant (its isomorphism torsor
is finite etale). The primitive relative factor
itself is algebraic, being the image of the
cyclotomic rational projector after clearing
denominators in the relative Jacobian.

Use a relative divisor (or a section after finite
cover) to map the smooth family into that primitive
Jacobian factor by Abel-Jacobi followed by the
projector. This fiberwise map induces the
primitive weight-one isomorphism. After the
finite base change it is an actual algebraic
map into A x U', for a fixed CM abelian variety A.

The relevant primitive H^2 of the smooth total
space over U' is H^1(U') tensor H^1(A), by the
Leray sequence: the selected primitive character
does not occur in R^0 or R^2, and U' is affine.
The map just constructed identifies this part
via the fiberwise H^1 isomorphism. A weight-two
class coming from the compact total surface
therefore lies in H^1(C') tensor H^1(A), where
C' compactifies U': this is the weight-two part
by the mixed Hodge structure of an open curve.
The kernel on restricting a smooth compact
surface to its open is generated in H^2 by
boundary divisor classes. After resolving
graphs, pushing back along the generically
finite base change, and projecting to the
non-Tate rational character summand, those
classes vanish. Thus V_t is in the image of an
ACTUAL algebraic correspondence from
H^1(C') tensor H^1(A), equivariant for the
selected cyclotomic action. The argument does
not use Hodge algebraicity of the unknown
surface tensor.

A further useful sufficient source law follows.
Suppose two matched surface profiles both have
such presentations via the SAME pure CM type
over a common cyclotomic subfield K, with matching
K-action on the target Hodge isomorphism. The
constant factors may have different multiplicities.
Then their K-equivariant Hodge isomorphism
is realized algebraically:

* The actual maps from the tensor products
  H^1(A) tensor H^1(C') onto the respective
  summands are surjective. Their transpose
  correspondences give Hodge injections, by
  nondegenerate polarizations on the projected
  primitive summands (and actual Kunneth
  projectors on the products).
* In the semisimple polarizable Hodge category,
  an equivariant Hodge map can be extended
  across these injections/surjections to a
  K-equivariant Hodge map of the two full
  tensor products. This is only a linear
  choice of a Hodge map; algebraicity follows
  from the next point, not from semisimplicity.
* Each constant weight-one Hodge factor
  is a free K-vector space with pure matching
  signature. A K-linear tensor-product map
  has a matrix expansion in a Q-basis of K
  whose coefficients are Q-linear maps on
  the two curve H^1 groups. At each embedding
  of K the common weight-one Hodge shift
  cancels. The Hodge requirement at all
  embeddings and invertibility of the field
  embedding matrix show every coefficient
  map on the curves is itself a rational
  Hodge map. These are algebraic by
  Lefschetz (1,1) on the curve products.
  The K-linear maps on the constant abelian
  factors are algebraic by the weight-one
  Hodge isogeny theorem. Their tensor products
  therefore realize the required map.

Composition with the actual surface maps
gives the target algebraic correspondence.
We have not shown that all surface profile
collisions permit matching pure presentations.

For the fixed s=(7,11,31,39) at d44, take a=31,
e_y=11, b=7, z=39, c=11, m=4, e=1,
beta=-2, gamma=-5. Then clearing u denominators
by W=w u^2 gives

    W^4=T^31 (u^4-u^3-T^11 u).

There are four simple branch points of exponent
one, so the primitive fourth-root character
part of the fiber has pure signature (2,0)
or (0,2). Its abelian factor is isogenous to
two copies of the CM elliptic curve with
endomorphism field Q(i). The preceding proof
gives a genuine weight-one tensor presentation
for the s surface motive. This is a possible
route to its algebraic connection to the K3
model (K), but an equally compatible actual
presentation of T(K) has not been constructed.
A Hodge-theoretic half twist alone is not such
a presentation.

The finite pure-fibration search uses all
coordinate choices and beta in [-8,8] in
the stated small-conductor menu, with exact
cyclic-curve signature arithmetic. It is
not a proof that other fibrations or
correspondences cannot work.

## 6. Executed source tests and one direct minimal-degree refinement

The exact pure CM fibration criterion was tested with
all permutations, beta from -8 to 8, and the following
auxiliary degrees (each also admits the previous standard
distribution sources and every already solved pair atom):

- d0=35: k=1,2,3;
- d0=44: k=1,2,3,4;
- d0=52,51,55,68: k=1,2,3;
- d0=57: k=1,2.

No new target atom was obtained. Restricting the pure
signatures to every possible cyclotomic subfield of
the cyclic fiber field was also tested, allowing
the two presentations to have different field degrees,
with no new match. This is a limited search of the
explicit pencils (F), not an exclusion of other
fibrations. In particular the degree-44 K3 and Prym
models above are independent real geometric inputs,
but a matching actual half-twist correspondence for
the K3 is still needed.

The curve-profile test in section 1 has a stronger
unconditional conclusion whenever it succeeds. It
was run over all 41 minimal two-prime conductors <=300
with prime factors <=35 and auxiliary multipliers
{1,2,3,4,5,6,7,8,9,10,12,15,18,24,30} subject to
auxiliary degree <=1200. Exactly the seven already
solved pair supports were recovered. In particular
the (3,13) pair now has a DIRECT source at its minimal
degree 39 without the earlier auxiliary degree 78
surface lift:

    t=(2,5,32),   s=(1,16,22),
    t+(-s)=(2,5,32,38,23,17).

The weight-one profiles coincide at every unit,
so the tensor is an actual rational Hodge divisor
orbit on the product of two degree-39 Fermat curves.
By Lefschetz (1,1) and the explicit odd-dimensional
padding/return correspondence of section 1, this
is an algebraic primitive character on F_39^4.
The distribution parity is nonzero. The integral
compiler supplies the original minimal atom, and
the previous transfer theorem supplies its entire
higher-prime-power family. This is an unconditional
source simplification at the original conductor;
it is not a newly proved previously unsolved
prime support.

The companion scripts record the exact finite
arithmetic. The new K3 and pure-fibration geometric
arguments are mathematical derivations, not
Lean-verified theorems.
