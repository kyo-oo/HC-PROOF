# Discriminant source extraction for genuine quadric fibrations

Base checkpoint: `6665d6a7c4e4d05dd07380155b7f401516809c15`.
The target is the unchanged `GSTHodgeProofSpine.GSTHypothesis` on
canonical data. This is a new classical geometric source construction,
followed by the existing strict-word compiler. It handles singular
fibers, not just the smooth bundles of the preceding graph note.

## 1. Setup and relative correspondence map

Let B be smooth connected complex projective of dimension b, E a
vector bundle of rank r+2, and Y a smooth projective flat quadric
fibration f:Y→B of relative dimension r≥1 in P_B(E), defined by a
line-valued quadratic form. Use rational Betti cohomology, h the
relative hyperplane class. Initially assume every degenerate fiber
has corank one and the discriminant D is a smooth reduced divisor.
(The empty discriminant is allowed.) We distinguish r=2m and r=2m−1.

Write Q for the rational constant sheaf. We use the following
relative cycle-class construction. If S is smooth projective over
C, g:S→B proper, and Z is a cycle of pure dimension d supported
on S×_B Y, let a:|Z|→S and c:|Z|→Y be the projections. The
Borel–Moore fundamental class defines the morphism

    Q_|Z| → c^! Q_Y[2(dim Y−d)].

Indeed the dualizing complex on the smooth Y is Q_Y[2 dim Y],
so this is exactly the Borel–Moore class in degree 2d. Composing
with the adjunction unit Q_S→Ra_*Q_|Z| and the proper trace
Rc_*c^!Q_Y→Q_Y, and then pushing to B, yields

    Rg_*Q_S[−2(dim Y−d)] → Rf_*Q_Y.

Rational linear combinations are allowed. On global cohomology
this is precisely the ordinary pull–cycle–push map of the cycle
Z viewed on S×Y, of Hodge type (dim Y−d,dim Y−d). On any smooth
stratum on which the incidence is a smooth relative family, its
stalk map is the corresponding fiber class by base change. For a
cycle supported over a smooth divisor of B, compute the stalk on
a transverse smooth curve to that divisor by the ordinary refined
restriction and proper pushforward. We use only transverse slices
where the resulting total quadric space is smooth and the incidence
pulls back with its expected dimension. This is the sheaf-level
version of the GST actual-source transfer: the output is an
algebraic cycle operation, not a putative inverse to an analytic map.

Use also the global hyperplane maps

    Q_B[−2j] → Rf_*Q_Y,     0≤j≤r,

coming from the unit and cup product by h^j. These are algebraic
on global cohomology. In what follows a direct sum of these maps
and a relative incidence map is checked on every cohomology stalk.
An isomorphism on every cohomology stalk gives a quasi-isomorphism,
so there is no unproved degeneration or extension of a Leray
spectral sequence.

## 2. Fiber cohomology and the exact discriminant budget

A smooth projective quadric Q^r has one even cohomology generator
in each degree 0,2,...,2r, with a second generator in degree r if
r is even. The powers of h are nonzero, since integral h^r=2.
A corank-one quadric is the projective cone over a smooth Q^(r−1).
Removing its vertex gives the total space of a line bundle over
that Q. The compact-support sequence for the vertex and the Thom
isomorphism give

    H^0(Q_s)=Q;   H^k(Q_s)=H^(k−2)(Q^(r−1))(−1), k>0.

In particular for even r the degenerate fibers have exactly one
class per even degree; for odd r=2m−1 they have a second class in
degree 2m. In both parities the hyperplane maps are nonzero in all
of these ordinary even degrees. Thus the only extra fiber sector
is respectively over B\D or over D. This calculates the stalk
budget, but does not yet give an algebraic map hitting it.

## 3. Even-dimensional fibers: actual source on the branched cover

Suppose r=2m. Over U=B\D the two components of the maximal-plane
variety define an etale degree-two cover. Let π:S→B be the
normalization extending this cover. Local diagonalization of the
quadratic form at a corank-one fiber gives a unit nonsingular block
and a final coefficient t, with D=(t=0). The two components are
interchanged around t=0 (reflection in the final coordinate).
Consequently the normalization is the double cover locally s²=t.
It is smooth and projective, with involution τ; when D is empty,
S can be disconnected. A finite map has no higher direct images
of Q, so the anti-invariant part L^- of π_*Q_S is a rank-one
local system over U and has zero stalk at D.

Over π^−1(U) take the selected connected component F of the
maximal-plane family and its incidence I→F, I→S×_B Y. Its fibers
F_s are smooth projective homogeneous spaces of dimension
k=m(m+1)/2, and I→F is a P^m bundle. Let η be the relative
Pluecker class, t0=integral_Fs η^k>0. The relative cycle

    Z_U = (I→S×_B Y)_*(η^k cap [I])/t0

has dimension b+m. It gives a fiber plane class in the selected
ruling. Extend Z_U by closure of its finitely many cycle components
in S×_B Y, retaining their rational coefficients, to obtain Z.
No smoothness of the ramified total base change is asserted or
needed. The relative cycle map of §1 has shift 2m. Precompose
with the anti-invariant projector (1−τ^*)/2 on π_*Q_S.

At s∈U the two sheets correspond to the two plane classes a,b.
The anti-invariant vector (1,−1) maps to a−b. It is independent
of h^m=a+b: their square periods are 2(−1)^m and 2,
respectively, and their mutual pairing is zero. At D the
anti-invariant stalk is zero; the hyperplane powers already give
a basis. Therefore the direct sum map just defined is a
quasi-isomorphism:

    (⊕_(j=0)^r Q_B[−2j]) ⊕ L^-[−2m]  ≃  Rf_*Q_Y.

Taking cohomology gives an algebraic-map-induced rational Hodge
isomorphism (Tate twists are shown):

    H^l(Y) ≅ ⊕_j H^(l−2j)(B)(−j)
                  ⊕ H^(l−2m)(S)^−(−m).

The map FROM the right to the left is the hyperplane maps and
Z_*. In particular the inverse, as a rational Hodge isomorphism,
returns Hodge classes to Hodge classes without needing a separately
proved algebraic inverse. If the right-hand coefficients have
actual cycle representatives, the forward map constructs an
actual cycle representing any prescribed Hodge class on Y.
For the anti-invariant coefficient take (C−τ_*C)/2 if necessary.

## 4. Odd-dimensional fibers: actual source supported on D

Suppose r=2m−1, including conic fibrations (m=1). Over D the
radical is a line subbundle, and the smooth quotient quadric has
dimension 2m−2. The two components of its maximal-plane variety
define an etale double cover π:T→D (possibly disconnected).
For m=1 the quotient quadric is two points and this assertion
just says that a nodal conic has two components. Its cones are
maximal P^m's inside the singular fiber. Let g:T→B be the
composite and L^−=(π_*Q_T)^−, on D. Use the incidence of the
selected cones over T with the Pluecker power on the component
parameter space, normalized by its degree exactly as in §3.
This yields Z on T×_B Y of dimension (b−1)+m; its relative
shift is 2m. The anti-invariant map g_*Q_T[−2m]→Rf_*Q_Y
is supported on D. The issue is whether it has nonzero stalk
in the extra degree; *this* requires a normal calculation,
not merely counting the components.

At a point of D, restrict the base to a transverse smooth curve.
The total space X_C has dimension 2m and is smooth along the
fiber, since the only fiber singularity is the vertex and the
coefficient transverse to D has nonzero derivative there. Let
P be one maximal P^m in the special fiber. In the ambient
P^(2m)×C its normal bundle is O(1)^m ⊕ O. The hypersurface
normal sequence is exact (the smoothing supplies the missing
normal derivative at the vertex), so

    c(N_(P/X_C))=(1+h)^m/(1+2h),
    ∫_P c_m(N)=Σ_(i=0)^m binom(m,i)(−2)^(m−i)=(−1)^m.

Choose a plane P' in the opposite ruling meeting P in P^(m−1).
Their union is the linear complete intersection of the singular
quadric with their P^(m+1) span: the restricted form is a product
of two distinct linear factors. Thus on the smooth total space
[P]+[P']=[fiber]h^(m−1). Its restriction to the fiber is zero,
since the divisor class of the fiber is pulled back from the
base curve. Pairing the restrictions of the two plane classes
with P,P' therefore gives the matrix

    (−1)^m [[1,−1], [−1,1]].

This computation does not require smoothness of the special
fiber. It uses the self-intersections of its smooth planes in
the smooth transverse total space, and the projection formula.
All planes in each ruling are homologous in that fiber, hence
the normalized incidence map has the same two stalk values.
The restrictions of h^m and of the first plane class evaluate
on the pair P,P' by (1,1) and ((−1)^m,−(−1)^m). Their
2×2 determinant is −2(−1)^m. In particular the anti-invariant
incidence map has nonzero stalk in the unique extra channel;
it is independent of h^m. The two classes span because §2
computed dimension two. Away from D only the hyperplane classes
are needed. Hence, writing i:D→B,

    (⊕_(j=0)^r Q_B[−2j]) ⊕ i_*L^−[−2m]  ≃  Rf_*Q_Y,

and taking cohomology gives

    H^l(Y) ≅ ⊕_j H^(l−2j)(B)(−j)
                  ⊕ H^(l−2m)(T)^−(−m).

Again the displayed forward map is algebraic on global
cohomology, including the supported term (proper pushforward
of the incidence after pulling a coefficient from T). This
proves genuine new source birth on the ORIGINAL singular
fibration total space; it does not rely on a smooth-model
replacement for the singular fiber.

## 5. Results and the universal obstruction

For all such quadric fibrations over bases of dimension at most
three, EVERY rational Hodge class on the smooth Y is algebraic.
For an even fiber, the double cover S is smooth projective of
dimension b≤3. For an odd fiber, T is smooth projective of
dimension b−1≤2. On these varieties the statement follows from
Lefschetz (1,1), hard Lefschetz and the degree-zero and top-degree
cycle classes, componentwise. Apply the exact decompositions
above to the given class; pick representatives of its coefficient
classes; apply the forward algebraic maps. There is no new Hodge
hypothesis in this range. The previous arbitrary-X strict
converse then supplies a single realized word and native cyclic
seed for each weight on Y. This is a mathematical extension of
that compiler, not yet a Lean implementation of the geometry.

For odd r and dim B≤4, every *discriminant* coefficient is still
algebraic without assuming Hodge on B. For arbitrary dimensional
B, the base Hodge spaces are exactly the residual input for the
hyperplane summands, and the indicated discriminant anti-invariant
Hodge space is the input for the new summand. The base input
cannot be suppressed: for any γ∈H^(2p)(B,Q),

    (1/2) f_*(h^r f^*γ)=γ.

Thus any actual cycle for f^*γ returns an actual cycle for γ.
This is why arbitrarily increasing the quadric fiber dimension
cannot prove the universal GST statement by itself. Moreover
these low-base-dimension total spaces cannot dominate an arbitrary
smooth projective X of general type and dimension >3: the
restriction of a dominant map to the connected family of rational
curves covering a general smooth quadric fiber must be constant
on that fiber (otherwise the target is uniruled). The resulting
image has dimension at most dim B. This rejects the proposed
universal transfer by domination, not the GST target itself.

## 6. Evidence

The original Wolfram calculation checked the corank-one
normal-bundle top coefficient and stalk determinant for m=1,...,12.
The expanded executable `quadric-discriminant-check.wl` now checks
the more general formula of §9 over 42 parameter pairs. The binomial theorem in §4 proves both for
all m; the finite check is only an arithmetic cross-check, not
a proof that the incidence map exists. The sheaf and cycle
arguments of §§1–4 are the classical mathematical derivation.

## 7. Odd fibers with ordinary double-crossing discriminant

The odd-dimensional result extends to a controlled corank-two
boundary. Assume D is a normal-crossings divisor with only double
crossings, smooth corank-one strata, and at every crossing the
quadric form is locally analytically equivalent (up to units) to

    q_0(x_1,...,x_(2m−1)) + t u² + s v²,

where q_0 is nondegenerate and t,s are transverse base parameters.
This includes an ordinary nodal discriminant of a conic bundle
whose total space is smooth. Let N→D be the smooth normalization.
On its open part away from crossings the quotient ruling cover is
the degree-two cover of §4. On each normalized branch through a
crossing the remaining coefficient, s or t, is the smoothing
parameter of its quotient even quadric. Monodromy interchanges
the two rulings just as in §3. Hence the normalized finite cover
T→N is smooth, locally a double cover branched along the smooth
preimage of the crossing locus. Both N and T are projective.
The composite g:T→B is finite, and the anti-invariant part of
its pushforward constant sheaf has zero stalk at crossings,
including self-crossings, since each normalized branch has a
single point fixed by the sheet involution.

For m≥2 a corank-two fiber is the projective cone with vertex
P¹ over a smooth odd quadric of dimension 2m−3. Its complement
of the vertex is a rank-two vector bundle over that quadric.
By the Thom isomorphism and the compact-support exact sequence,
H^0 and H^2 are supplied by the vertex and, for k≥4,
H^k=H^(k−4)(Q^(2m−3))(−2). Odd cohomology vanishes. Thus exactly
one even cohomology class survives in every ordinary degree.
For m=1 the fiber is a double line, whose Betti cohomology is
that of its underlying P¹, giving the same conclusion. The
hyperplane powers remain nonzero (the top hyperplane class has
nonzero degree on the reduced support). There is no extra
stalk at crossings, matching the zero anti-invariant stalk.

Take the closure of the normalized incidence cycle of §4 over
the open part of T in T×_B Y. It has the same pure cycle
dimension (b−1)+m and shift 2m; no assertion of flatness at
corank two is required. Its anti-invariant relative map is
already an isomorphism onto the extra channel at every ordinary
corank-one point by the transverse normal calculation. At a
crossing its domain stalk vanishes; the hyperplane powers are a
basis there. Therefore testing all stalks again proves

    (⊕_j Q_B[−2j]) ⊕ (g_*Q_T)^−[−2m] ≃ Rf_*Q_Y.

The same global algebraic source construction and low-dimensional
base conclusion follow. This extension uses no assumption that
an incidence class remains independent where the two geometric
rulings coalesce. The exact degeneration budget says it must
not remain independent there.

## 8. Even fibers with ordinary double-crossing discriminant

The even-dimensional case also admits a complete controlled
corank-two construction, but requires a second supported source.
Assume r=2m and the same double-crossing local models, now with
q_0 on 2m nonsingular coordinates. Let C be the smooth locus of
double crossings (closed because triple crossings are excluded).
At C the radical is a rank-two subbundle of E|_C. The projective
cone with vertex P¹ over Q^(2m−2) has precisely one extra degree,
now degree 2m+2, by the Thom calculation of §7 (with an even
rather than odd base quadric). The corank-one stalk has no extra
sector, and the smooth stalk has the extra degree 2m.

Let S be the discriminant double cover of §3, normal and locally
z²=ts at the crossings. Blow up its singular locus to obtain
S~→S; this is smooth because transversally it is the resolution
of the ordinary surface double point. The involution lifts to
S~. Write π:S~→B. Its fiber at C is a projective line. The
involution acts trivially on the two rational cohomology groups
of that projective line, including H² because it is a holomorphic
automorphism. Thus the anti-invariant direct summand of
Rπ_*Q_S~ has zero stalk in *every* degree along C. Along the
corank-one stratum it has zero stalk as before, and over the
smooth locus it is the degree-zero rank-one ruling local system.
The anti-invariant summand can be taken by the rational idempotent
(1−τ^*)/2 in the bounded constructible derived category.

Extend the selected-plane cycle of §3 by closure to S~×_B Y.
The relative map from (Rπ_*Q_S~)^−[−2m] again hits precisely the
extra smooth stalks independently of the hyperplane basis. It
cannot hit an extra crossing stalk, since its entire anti-invariant
stalk vanishes there. We therefore construct a separate cycle.

The quotient even quadric Q^(2m−2) over C gives an etale ruling
cover T→C, smooth projective of dimension b−2. Its selected
maximal P^(m−1)'s cone with the radical P¹ to maximal P^(m+1)'s
in the corank-two fiber of Y. Let g:T→B be the composite and
construct their normalized relative incidence class as in §4.
It has dimension b−2+(m+1)=b+m−1, so its relative shift is 2m+2.

At a point of C take a transverse smooth surface in the base.
The total quadric hypersurface is smooth in the transverse model:
on the radical projective line the derivatives u² and v² with
respect to t and s cannot vanish together. The normal sequence
of a maximal P=P^(m+1) in this smooth total space is

    0 → N → O(1)^m ⊕ O² → O(2) → 0.

Its top Chern degree is

    ∫_P c_(m+1)(N)
      = Σ_(i=0)^m binom(m,i)(−2)^(m+1−i)
      = 2(−1)^(m+1).

Choose an opposite plane P' with intersection P^m. Their sum
is the cycle of the special fiber cut by the span P^(m+2),
namely [fiber]h^(m−1). In the smooth transverse total space the
fiber class is pulled back from the base surface (flatness),
and has zero restriction to its fiber. Therefore the two-plane
intersection matrix is 2(−1)^(m+1)[[1,−1],[−1,1]]. The
restrictions of h^(m+1) and of the incidence from the first
ruling evaluate on the two planes by (1,1) and
(2(−1)^(m+1),−2(−1)^(m+1)). The determinant is nonzero. Their
independence in the two-dimensional crossing stalk is proven;
the anti-invariant incidence supplies the required extra class.
This is again a normal-bundle calculation in a smooth transverse
total space, not an application of duality to a singular fiber.

Combining the three maps gives the quasi-isomorphism

    (⊕_j Q_B[−2j]) ⊕ (Rπ_*Q_S~)^−[−2m]
                     ⊕ (g_*Q_T)^−[−2m−2]  ≃  Rf_*Q_Y.

Indeed at a smooth point the first two terms span, at a
corank-one point only the first term survives, and at a crossing
the first and third terms span. No additional direct images in
any stalk occur. Taking global cohomology gives the rational
Hodge decomposition via the actual algebraic forward map

    H^l(Y) ≅ ⊕_j H^(l−2j)(B)(−j)
             ⊕ H^(l−2m)(S~)^−(−m)
             ⊕ H^(l−2m−2)(T)^−(−m−1).

For b≤3, all of B,S~,T have dimension ≤3, so every rational
Hodge class on Y has an actual algebraic cycle by this formula.
All-weight strict GST follows mathematically from the same-X
compiler. For b≤5 the last, double-crossing source sector is
unconditional even without solving the other two source spaces,
since dim T=b−2≤3. This is a distinct, nonzero new sector;
merely taking a resolution of the discriminant double cover and
using its anti-invariant middle classes misses it completely.

## 9. Arbitrary simple-normal-crossing diagonal degenerations

The preceding two-crossing calculation is the first case of a
uniform construction, with all crossing depths allowed. Assume
D=∪_(i∈J) D_i has simple normal crossings (each global component
is smooth). At the stratum where exactly k components meet,
assume the quadratic form is locally analytically diagonalized as

    q_0(x_1,...,x_(r+2−k)) + Σ_(j=1)^k t_j u_j²,

with q_0 nondegenerate and the t_j independent transverse
parameters. Assume k≤r+1, so the form is never identically zero.
The rank drops by precisely k. The total space is smooth in
this local model because on the singular vertex not all u_j
are zero and the corresponding transverse derivatives are u_j².
These are explicit hypotheses on the quadric degeneration, not
claims about all projective morphisms or all varieties.

For I⊆J put D_I=∩_(i∈I) D_i (D_empty=B), and U_I=D_I minus
the remaining D_j. Work componentwise on the smooth projective
D_I. At a point of U_I with k=|I|≥1 the fiber is a projective
cone with vertex P^(k−1) over Q^(r−k), except the rank-one
case k=r+1, when it is a double P^r. The complement of the
vertex is the total space of a rank-k vector bundle, giving
by the compact-support sequence

    H^d(Q_s) = H^d(P^(k−1))                 if d<2k,
    H^d(Q_s) = H^(d−2k)(Q^(r−k))(−k)       if d≥2k.

Indeed the vertex has no cohomology in degrees ≥2k−1 and
the complement has compact-support cohomology only in even
degrees ≥2k. Every ordinary even degree has one class, and
there is exactly one extra class in degree r+k if r−k is even
and nonnegative. The rank-one case has no extra class. For
k=0 the smooth-quadric formula applies. The hyperplane basis
is nonzero at every stratum (on the reduced support if rank
one). Hence there is at most ONE extra fiber sector at each
point of B, but the degree of that sector changes with k.

For each nonempty U_I with r−k even and nonnegative (this
includes I=empty if r is even), define a=r/2−k/2, l=a+k.
The radical on U_I is a rank-k vector bundle (zero if k=0).
The smooth quotient quadric is Q^(2a), whose two maximal-plane
rulings define a degree-two cover T_I^o→U_I. It selects a
maximal plane of dimension l in the original fiber, by taking
the cone over a selected P^a. Normalize the cover over D_I.
At a point with additional components through it, the form
on the quotient has the local model with the additional
coordinates as smoothing parameters. Its discriminant cover
is locally

    z² = product of the remaining boundary coordinates

(up to a unit, which has a local analytic square root). This
follows directly over the complement by taking square roots
of the diagonal coefficients: moving around any one missing
coordinate induces one reflection of the quotient quadratic
space and exchanges its two maximal-plane components. The
normalization extends this character cover uniquely.

### A smooth cover with zero anti-invariant boundary stalks

The branch boundary on D_I is simple normal crossings. It
may have several connected components, which can be treated
as distinct divisors. Blow up the intersections of pairs of
branch components successively, taking strict transforms of
the branch components after every blowup. Each center is a
smooth intersection of coordinate divisors; the total
boundary remains SNC in the blowup coordinate charts. A
chosen pair becomes disjoint, and already disjoint pairs
remain disjoint. This finishes after finitely many pair steps.
The exceptional divisors are *not* branch divisors because
the total branch multiplicity at the generic pair center is
two. Equivalently, in the normalized cover the square root
can be divided by the exceptional coordinate. Therefore
after these blowups the normalized double cover of the blown
up D_I has disjoint smooth branch components and is itself
smooth projective. Denote it by T_I, its lifted sheet
involution by τ_I, and the composite proper map to B by g_I.
It is unchanged over U_I.

Here is the essential boundary test, including all higher
direct images. Locally at a point q∈D_I\U_I, trivialize
units analytically and fix the coordinates parallel to its
boundary stratum. In the transverse coordinates, this sequence
of blowups is toric: every center is an intersection of two
coordinate strict transforms and the double cover on the open
torus is the connected torus with equation z²=t_1...t_s,
s≥1. Its normalization in the toric blowups is toric as well
(the affine monomial chart rings are normalized by saturating
the character semigroup in the index-two lattice). The deck
involution is the torus element (t_1,...,t_s,z)=(1,...,1,−1).
The entire connected covering torus acts on the fiber over
the transverse origin because that origin is fixed by the
base torus. In particular a path in the connected complex
torus from the identity to the involution gives a homotopy of
their actions ON THAT FIBER. They induce the same maps in
rational cohomology, in every degree, even if the fiber is
reducible. Proper base change now implies

    ((Rg_I* Q_TI)^−)_q = 0     for every q∈D_I\U_I,

while over U_I it is the rank-one ruling local system in
degree zero. Outside D_I it also vanishes. The rational
anti-invariant derived summand is obtained by splitting the
idempotent (1−τ_I^*)/2; no resolution theorem for arbitrary
singular double covers or guessed degeneration of a spectral
sequence is needed. This proves that the resolution contributes
no spurious anti-invariant sectors even at deep crossings.

### Original-X incidence reaches every surviving sector

On T_I^o normalize the selected-cone incidence by the top
Pluecker degree of its parameter space, as in §3. Its cycle
dimension is b−k+l and its shift in the relative map of §1
is 2l=r+k. Take its closure in T_I×_B Y, with rational
coefficients, and restrict its relative map to the anti part.
At q∈U_I, k≥1, restrict to a transverse k-dimensional smooth
base slice. The total space of the slice is smooth of dimension
r+k=2l. A selected maximal plane P=P^l lies in P^(r+1)×slice.
Its hypersurface normal sequence is

    0 → N → O(1)^(a+1) ⊕ O^k → O(2) → 0.

The map on the right is onto: away from the radical the
quadratic form gives the missing normal derivative, and on
its radical some transverse derivative u_j² is nonzero.
Since l=a+k≥a+1, the entire binomial sum occurs in the top
coefficient, giving the exact formula

    ∫_P c_l(N) = Σ_(j=0)^(a+1) binom(a+1,j)(−2)^(l−j)
                 = (−1)^l 2^(k−1) = c.

An opposite plane P' can be chosen with intersection P^(l−1)
by choosing adjacent maximal isotropic spaces in the quotient.
Their union is the linear cut of the singular quadric by
their P^(l+1) span, of cycle class [fiber]h^a in the smooth
transverse total space. The fiber cycle is the flat pullback
of the base point, so this class restricts to zero on the
fiber. The two-plane pairing matrix is c[[1,−1],[−1,1]].
On P and P', respectively, the hyperplane power h^l evaluates
to (1,1), and the first plane class to (c,−c), giving determinant
−2c. The anti-invariant vector yields twice the latter and
has determinant −4c. These are nonzero for EVERY k≥1.
At k=0 use the already proven smooth ruling calculation.
Thus all extra stalks of Rf_*Q_Y are hit by actual algebraic
incidence maps, at the exact degree where they occur.

At any q∈B, only the extra summand indexed by its EXACT
stratum can have nonzero stalk (all earlier strata have
vanishing anti-invariant boundary stalks, incomparable ones
are absent, deeper ones do not contain q). Together with the
hyperplane powers it spans all cohomology stalks. This proves
the quasi-isomorphism of bounded constructible complexes

    (⊕_(j=0)^r Q_B[−2j]) ⊕
      (⊕_(I: r−|I| even ≥0) (Rg_I*Q_TI)^−[−r−|I|])
             ≃ Rf_*Q_Y.

Empty strata are omitted. Taking global cohomology provides
the algebraic forward rational Hodge isomorphism

    H^d(Y) ≅ ⊕_j H^(d−2j)(B)(−j)
          ⊕ ⊕_I H^(d−r−|I|)(T_I)^−(−(r+|I|)/2).

For b≤3, every T_I has dimension b−|I|≤3, so all coefficient
Hodge classes are algebraic by the low-dimensional theorem.
Apply the forward algebraic maps to their representatives:
this gives all actual native sources on Y, in every weight,
for ARBITRARY r and degenerations of ARBITRARY crossing depth
allowed by the explicit hypotheses. The existing strict GST
compiler on Y then constructs a single cyclic word and seed.
For arbitrary b, every individual stratum with |I|≥b−3 has
unconditional algebraic anti-invariant source coefficients.
This covers new source sectors in arbitrarily high total
dimension, while the base coefficient obstruction of §5
is unchanged. The conclusion is not the universal theorem
for arbitrary smooth projective complex schemes.

## 10. Polynomial inverse in the algebraic source category

The decomposition gives more than a sufficient source theorem.
Let M^d denote the displayed direct sum of shifted rational
cohomology groups of B and the anti-invariant T_I, and F:M→H*(Y)
the algebraic forward map (all degrees simultaneously). Equip
M with a nondegenerate rational graded pairing of total degree
2 dim Y by pairing its j-th B summand with its (r−j)-th B
summand by Poincare duality on B. Pair each T_I summand with
itself using its Poincare pairing: 2 l + dim T_I = dim Y,
so the shift is correct. The anti-invariant pairing is
nondegenerate since τ_I is an isometry of Poincare duality
and the + and − eigenspaces are orthogonal. The pairing on M
need not coincide with the transported pairing from Y.

The adjoint F^dagger:H*(Y)→M is an algebraic map: transpose
each incidence correspondence, use the transpose hyperplane
map in the opposite B index, and use the algebraic projector
(1−Γ_τI)/2 on the T_I summands. All these shifts follow from
the just-checked complementary degree identities. Since F
is an isomorphism and both pairings are nondegenerate,
F^dagger is an isomorphism, too. Thus A=F^dagger F is a
rational invertible degree-zero matrix on the FINITE total
cohomology M. If χ_A(t)=t^N+c_(N−1)t^(N−1)+...+c_0 is its
characteristic polynomial, c_0≠0 and Cayley–Hamilton gives

    A^−1 = −c_0^−1 (A^(N−1)+c_(N−1) A^(N−2)+...+c_1 Id).

Every power is a finite composition of actual algebraic
correspondences, including the identities on the summands
(which are the diagonal and the indicated anti projector).
Hence F^−1=A^−1 F^dagger is algebraic on rational cohomology.
No claim of equality of correspondences modulo rational
equivalence is needed. Neither an inverse to hard Lefschetz
nor a new standard conjecture has been assumed. This is
precisely a GST finite polynomial return on the geometric
coefficient space, now with both comparison maps realized.

Consequently all-weight rational Hodge algebraicity of Y
is EQUIVALENT to all-weight rational Hodge algebraicity of B
and algebraicity of every rational anti-invariant Hodge
class on every T_I. The reverse direction is §9. For the
forward direction take any coefficient Hodge class, embed
it as the single nonzero component in M, realize its F-image
on Y by a native cycle, then apply the corresponding component
of the actual algebraic F^−1. This returns the input class
on the actual B or T_I. Negative or missing weights are zero.
By the existing arbitrary-X correspondence compiler the same
criterion is equivalent to the original all-weight GST law
on the canonical data of Y. The criterion is exact even for
higher-dimensional bases, and identifies which source spaces
would have to be solved to extend this particular family.

## 11. Self-review and computational receipt

Checked against the exact original GST target at the pinned
base, without introducing an alternative GST condition.
Dependency order: classical relative fundamental class and
proper base change → fiber cohomology and explicit ruling
incidence → covering resolution stalks → quasi-isomorphism →
Hodge compatibility of actual cycle correspondences → source
construction → previously recorded strict compiler. The
polynomial inverse uses only Poincare adjoints, finite rational
linear algebra and algebraic composition.

* Stalks: ordinary smooth case, corank one, two, all k≥1,
  and rank-one nonreduced fiber are covered separately.
* Shifts: for I the source cycle dimension b−k+l gives shift
  2(b+r−(b−k+l))=2l since 2l=r+k; the source Poincare degree
  also agrees after shifting (dim T_I+2l=dim Y).
* Normal sequence: checked on the radical as well as off it.
  The projection of the anti vector is twice the first ruling
  contribution modulo the hyperplane channel; the determinant
  is nonzero, not merely a count of ruling components.
* Cover resolution: anti stalk vanishing is checked for every
  cohomology degree on the boundary via the connected torus
  action on the fiber, not merely degree zero or a smooth cover
  assertion. The branch normalization is unchanged over U_I.
* Algebraic coefficients: the forward and inverse maps use
  rational algebraic correspondences. This is cohomological
  Hodge algebraicity, not an asserted isomorphism of integral
  Chow motives or a kernel-checked Mathlib implementation.
* Wolfram exact check: 42 pairs (0≤a≤6, 1≤k≤6), all top
  coefficient identities and nonzero 2×2 determinants true.
  The binomial identity, not the bounded experiment, proves
  the formula for every a≥0,k≥1.

Review is a self-review of the classical derivation. Standard
Betti six-functor, Thom, Poincare, Hodge, and algebraic cycle
class operations are used in their classical meanings;
these geometric ingredients have not been formalized in Lean.
The universal GST source problem remains the original target.

A second universal transfer obstruction follows WITHOUT the
uniruledness argument: if dim B≤3, the Hodge isomorphism of §9
implies H^{u,v}(Y)=0 whenever |u−v|>3, since Tate shifts preserve
u−v and all coefficient varieties have dimension at most three.
A generically finite surjective morphism from such a Y to X
would give an injection on rational Hodge cohomology by
push–pull. In particular it is impossible when X has a
nonzero H^{n,0} for n>3 (for example a product of n elliptic
curves). This obstruction tests the possible generalization
of the actual source theorem, not the conjecture itself.
