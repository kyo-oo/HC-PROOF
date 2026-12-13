# GST cardinal source birth through the canonical variable normal function

Base remote: 7a420f7d0ca24b875fcd6f517aaf18f370776d3c (CI #216 green).
Continuation of gst-ample-pencil-unit-return.md and the owner's
GSTCardinalHilbertComponentSource, GSTPermanentGeometryReserve and
native Worldtrace source-return. The target remains actual algebraic
sources on the original X, then the unchanged strict GST orbit law.

This note proves an exact cardinal spreading theorem for actual
fiberwise Abel--Jacobi sources, not only flat cycle classes. It
pins the relevant variable normal function independently of a
choice of Deligne lift and gives a precise finite-cover digit test.
It does NOT prove that the necessary fiberwise coincidences exist
for every prescribed primitive class.

## 1. Original-X setup and the marked class

Use the ample-pencil construction in gst-ample-pencil-unit-return.md:
X is smooth projective of dimension 2p, Y smooth projective of
dimension 2p+2, f:Y->P^1 the general high-degree Lefschetz pencil
with smooth base, and actual cycle operators T=j_*q^* and
R=q_*j^* satisfying R T=-id. Assume lower original codimensions
<=p-1 algebraic; for p=2 this input is unconditional.

Let a be a rational primitive (p,p) class annihilating every
actual codimension-p cycle under the intersection form.
Put b=T(a). The preceding proof shows that b restricts to zero
on each smooth fiber, is nonzero on the smooth open family if
a!=0, and all support Tate classes on the finitely removed
fibers in the required degree are algebraic. We retain those
hypotheses, not a general singular-fiber assertion.

Write d=2p+1, U an affine smooth-pencil open in P^1,
V_t the smooth fiber, and H=R^d f_* Q(p+1), a polarizable
weight -1 variation. Multiplying b by one nonzero integer
if necessary, choose an integral Hodge class with zero
integral restriction on every fiber. This is possible
because the torsion group of H^(d+1)(V_t,Z) has one finite
exponent on connected U. Work on integral local systems
modulo torsion where appropriate.

On smooth projective Y the Deligne cohomology exact sequence
allows an integral Deligne lift of b. Its fiber restriction
defines an admissible normal function nu in the family of
intermediate Jacobians J(H). We use the standard normal
function construction from a global Hodge class restricting
to zero, and the standard identification of its topological
invariant delta(nu) with the left-hand Leray component of
b|Y_U:

    0 -> H^1(U,H) -> H^(d+1)(Y_U,Q)(p+1)
      -> H^0(U,R^(d+1) f_* Q(p+1)) -> 0.

A different sign convention for delta merely changes both
the class and cycle normal functions by the same sign.
The construction and identification are the classical
Deligne/normal-function input (C113 in the atlas). They
do not give an algebraic cycle representing b.

## 2. Remove every constant source coordinate without a cycle projector

Let H_inv be the rational invariant subvariation, given by
restriction of H^d(M,Q)(p+1) from the pencil ambient M by
the invariant cycle theorem. The polarization gives its
nondegenerate orthogonal variable complement H_var, hence

    H = H_inv direct_sum H_var.

The invariant part is a constant polarized weight -1
Hodge structure. For U=P^1 minus finitely many points,
H^1(U,Q) is pure of weight 2 (type (1,1)). Therefore

    H^1(U,H_inv) = H^1(U,Q) tensor H_inv

is pure of weight 1, and admits no nonzero rational Tate
class of weight 0. The geometric Leray injection above
respects mixed Hodge structures. It follows that the
Tate class delta(nu) has ZERO invariant component. The same
is true of the Leray class of any actual algebraic cycle
on the open family restricting homologically trivially
to its fibers.

Let P_var denote the rational variation projector onto
H_var. Choose one positive integer N clearing its lattice
denominators. The integral morphism N P_var defines
an admissible-normal-function homomorphism on the family
of Jacobians. Set

    nu_var := (N P_var)(nu).

Crucially this marked normal function is independent of
the choice of Deligne lift of the fixed integral b:
the difference of two lifts is in J^(p+1)(Y), and its
restriction to a fiber has image in the invariant cohomology,
again by the invariant cycle theorem (restriction of global
cohomology is invariant). N P_var kills this image. The same
argument applies after a simultaneous integer normalization
of the integral class. Thus the variable target is not
an arbitrarily assigned coordinate shift.

No algebraicity of P_var is presumed. It is used ONLY
to compare admissible normal functions and topological
invariants, never to construct a Chow cycle.

## 3. Cardinal source theorem: from actual cycles at varying fibers

Define the exceptional-match set E_b inside U(C) by:

    t belongs to E_b iff there exist positive integers A,K
      and an actual integral homologically trivial
      codimension-(p+1) cycle Z_t on V_t such that

       K (A nu_var(t) - (N P_var) AJ(Z_t)) = 0 in J(H_t).

The positive integers allow rational cycle scaling and finite
torsion ambiguity. This is a statement about the genuine
Abel--Jacobi invariant of an algebraic cycle, not the Hodge
type of an arbitrary vector or the fact that all even
fiber-Hodge classes are algebraic.

**Theorem.** If E_b is uncountable, the marked class b has an
actual rational algebraic representative on Y, hence the
original class a has an actual rational algebraic
representative on X. More strongly it suffices that the
matching points are not contained in the countable union of
finite nondominant matching sets described below. With finitely
many Hilbert-tuple types and fixed bounded A,K, infinitely
many points suffice.

**Proof.** A signed integral cycle in a fiber can be written
as a finite list of integral closed subschemes, with integer
multiplicities and signs. Enumerate the relative Hilbert
schemes of the possible finite tuples of Hilbert polynomials,
integer coefficients and signs. There are countably many such
types, each a finite-type scheme over U. Their universal
flat families yield algebraic relative cycles with their
actual top-dimensional fundamental cycle multiplicities.
Stratify their reduced supports into finitely many smooth
connected locally closed strata. The cohomology class of
the fiber cycle is locally constant in the pulled-back
integral local system; retain strata on which the signed
class is zero, including torsion if present. These strata
cover every witness in the definition of E_b.

For each retained stratum S, let Z_S be its actual relative
cycle and let nu_S=AJ(Z_S) be its admissible cycle normal
function. The pullback of nu_var to S and the projected
function (N P_var)nu_S are admissible. For each A,K the
equality locus

    L_(S,A,K) = zero locus of
          K(A nu_var|S - (N P_var)nu_S)

is algebraic, by the algebraicity theorem for zero loci of
admissible normal functions (atlas C114; Brosnan--Pearlstein,
and M. Saito). This is the essential new input beyond the
owner's existing cardinal Hilbert descent for flat classes.
It does NOT imply existence of any zero.

There are only countably many loci. Chevalley's theorem
says their images in U are constructible. Since U is a
curve, each nondominant image is finite. Thus uncountably
many matching t force a dominant locus. With finitely many
Hilbert tuple types and bounded A,K there are finitely
many loci, so infinitely many matching t already force
dominance. Equivalently, one point outside the countable
union of all nondominant images suffices. This "very
general" set is defined by these loci; it is not claimed
to be the generic points over an a priori given field of
definition of X.

Choose an irreducible dominant component of a locus.
A closed point on its generic fiber over C(U) has finite
residue extension; its closure projects generically finitely
and dominantly onto U. Normalize that curve and shrink U
to a nonempty U0 over which it is finite etale of degree e.
Denote the resulting cover g:C->U0. Pull back the actual
universal cycle to the smooth proper family Y_C=Y_U0 x_U0 C.
The equality of normal functions gives, over Q,

    N P_var delta(AJ(Z_C)) =
        A g^*(N P_var delta(nu)).

The actual signed cycle Z_C has fiberwise zero class. Use the
proper finite map pi:Y_C->Y_U0 and form the ACTUAL cycle

    W = (1/(A e)) pi_* Z_C.

Fiberwise the sum of the homologically trivial classes is zero.
Leray is natural for finite trace: the trace on its left
term is the local-system cohomology trace. As trace composed
with pullback multiplies by e, we have

    N P_var delta(AJ(W)) = N P_var delta(nu).

Here rational cycles mean linear extension of the cohomological
topological invariant; an actual integral normal function can
equivalently be used after multiplying denominators.

Both cycle and target Leray classes on U0 are Tate classes
in the geometric mixed Hodge structure. The same
weight argument as section 2 on the smaller punctured
P^1 shows the invariant components vanish. The displayed
equality thus implies equality of the FULL rational
Leray classes, and hence cl(W)=b on Y_U0. At no point is
P_var applied to the Chow cycle: W is a literal finite
proper push of a relative algebraic cycle.

Close W in projective Y. The difference of its class from b
is a Tate class supported on the finitely removed fibers.
By the established support calculation in the ample-pencil
note (including any additional removed smooth fibers),
lift this difference to a Tate homology class on the union
of the fibers and choose an actual cycle there. Adding
its proper push corrects the closure. Let W_bar be the
actual corrected cycle with class b. Then

    Z_X = - R(W_bar)

is an actual rational algebraic cycle on X and cl(Z_X)=a
by the unit-return identity, with the initial nonzero
integer normalization divided out. QED.

## 4. Exact dichotomy and why the geometric target is stronger than a rank test

Conversely, if a has an actual rational algebraic representative,
then b=T(a) does also. After a common integer normalization
(including integral torsion), its cycle Deligne class is a
lift of the normalized b. Restrict the genuine cycle to the
open smooth family, after removing vertical support if
necessary. Its fibers are homologically trivial because
b restricts to zero. Their projected Abel--Jacobi normal
function is the canonical nu_var of the normalized class
by section 2, and supplies witnesses in E_b on that open.
The integer normalization is absorbed by A in the definition
of E_b.

Hence for the marked class of this ample pencil:

    a algebraic  => E_b contains a nonempty Zariski open,
    E_b uncountable => a algebraic,
    a not algebraic => E_b at most countable.

The converse does not assert all Deligne lifts themselves
are cycle normal functions; only the canonically projected
function and the required topological invariant matter.
Uncountability here is an actual source-birth mechanism:
it promotes fiberwise algebraic cycles to one algebraic
family, and an explicit finite trace returns the requested
original-X class. The outstanding requirement is the
UNRESTRICTED existence of matching fiberwise cycles (or
an alternative source), not a new arbitrary assumption
of a native basis.

## 5. Three route discriminator: continuous algebraic parts do not suffice

The existing gst-pencil-niveau-source-return.md already
gives a sextic pencil counterexample to deriving a level-one
subvariation from a Tate Leray class alone. In this particular
high-degree ample pencil the same obstruction can be seen
directly, and explains why section 3 uses ALL homologically
trivial cycles rather than just algebraically trivial ones.

The variable H^d of a general Lefschetz pencil is irreducible
as a rational monodromy representation: the vanishing cycles
span it, their intersection form is nondegenerate, and a
nonzero invariant subspace must contain one vanishing cycle
by applying its Picard--Lefschetz transvection, then all by
conjugacy. Conjugacy and the full system's monodromy follow
by the fundamental group surjection from a general pencil
in the discriminant complement. The standard Lefschetz
inputs are precisely those used in the earlier pencil
niveau counterexample. Irreducibility persists under
finite-index restriction: a finite-index subgroup
contains some positive power of each local transvection,
and T^m-I=m(T-I) for the rank-one nilpotent odd-dimensional
Picard--Lefschetz transvection. Stability under the power
implies stability under T over Q. The meridians generate
the pencil monodromy.

For sufficiently large pencil degree m, the variable
summand contains nonzero type (d,0) before twisting.
Indeed adjunction gives
K_(V_t)=(K_M tensor A^m)|_(V_t). The restriction sequence
from K_M tensor A^m has kernel K_M; h^0(K_M tensor A^m)
grows unboundedly, while h^0(K_M) is fixed. Hence h^(d,0)
of the smooth fiber exceeds the fixed ambient contribution.
In the target d=2p+1>=5, a curve correspondence H^1(C_t)(-p)
can have only types (p+1,p),(p,p+1), incompatible with
surjectivity onto this irreducible variable variation.

Thus a relative correspondence from a curve variation,
including after finite etale cover, cannot surject onto
the nonzero variable part. Passing to a finite cover does
not evade the obstruction. This rules out the proposed
universal solution through a continuous abelian-scheme
source alone; it does NOT rule out normal functions of
general homologically trivial cycles. Indeed the previous
sextic fourfold plane example has an actual nonzero
primitive algebraic normal function despite this obstruction.

## 6. Native ternary finite cover precision: exact no-free-source test

There is another possible source route: match the full class
only modulo a power of 3 after a finite algebraic base cover.
The native trace has an exact precision cost that must
not be hidden by a rational scaling.

For a finite etale g:C->U0 of degree e let v=v_3(e). In
integral local-system cohomology modulo torsion, suppose an
actual cycle family has topological invariant

    delta_Z = A g^* delta + 3^k eta,

where eta lies in the integral lattice, A positive, and
delta the integral target. Trace gives

    Tr(delta_Z) = A e delta + 3^k Tr(eta).

If k>v_3(Ae), division of the actual rational traced cycle
by the appropriate 3-power, followed by a radix-unit
normalization, yields the first live digit in the
original Leray lattice. This is precisely the owner's
scale normalization in gst-owner-native-execution.md.
It must be followed by the genuine geometric boundary
and original-X return, not relabeling the lattice as Chow.
The statement is a congruence in the specified Leray
lattice; it is not an integral surjectivity assertion
for the compactification's full cohomology lattice.

In particular passing to a cover that simply kills a
nonzero target class modulo 3^k and choosing the ZERO cycle
cannot create a source: if g^*delta is divisible by 3^k,
then by trace e delta is divisible by 3^k. For delta
primitive at 3 this forces v_3(e)>=k, EXACTLY the failure
of the strict precision inequality. The same argument
for a target with valuation w requires v_3(e)+w>=k.
This is valid for every finite etale cover, not only
the affine torsor cover. A genuine cycle with nonzero
first digit is required.

## 7. Evidence and next attack

The three routes executed here are the cardinal
normal-function spread and trace (sections 1--4), continuous
niveau source discriminator (section 5), and the exact
radix cover precision test (section 6). The external
geometric inputs are the standard Deligne/normal-function
construction, zero-locus algebraicity, invariant cycles
and Picard--Lefschetz theory. These are already listed
in the branch's classical toolbox; no novel source
axiom is introduced. The new derivations have not been
formalized in Lean, and the external leaves have not
been independently rechecked against full literature
in this round.

Self-review: all cycle construction in the spreading
theorem occurs on actual Hilbert universal families,
finite trace, closure, algebraic boundary correction,
and the actual original-X unit return. The projector
is only a comparison device. Matching at finitely or
countably many points without a bounded family type is
not enough, and the theorem supplies no reason for
unrestricted matches. The missing universal source
is to produce matching algebraic Abel--Jacobi values
for the prescribed variable mark on a dominant
relative cycle family (or its radix-precision alternative).
The existing strict GST declaration and implication are
untouched. Neither prior CI nor this cardinal theorem
establishes the universal GST hypothesis.

## 8. One-charge finite precision version (no full basis needed)

This is the direct original-X detector, not a claim that the
target lattice is a cycle lattice.

For a fixed nonzero residual a as in section 1, let L be the
rational Hodge subspace of H^1(U,H) which is the image of the
rational Hodge classes on Y restricting to zero on smooth fibers.
For u in L choose a rational Hodge lift u_bar on Y and define

    ell(u) = integral_X a cup R(u_bar).

It is independent of lift: if two lifts differ by a class
restricting to zero on Y_U, their difference is a Tate
support class on removed fibers; the actual support-cycle
correction of the ample-pencil note represents it by an
algebraic cycle. Its return R is algebraic, annihilated by a.
The functional is rational linear, and vanishes on the
image of EVERY actual algebraic cycle on Y_U having
fiberwise zero class, by closure and algebraic boundary
correction. Meanwhile

    ell(delta_b) = integral_X a cup R(T(a))
                 = -integral_X a^2 != 0.

Here delta_b denotes the class in the left-hand Leray term
corresponding to b (use the fixed nonzero normalization
if the integral target was scaled). The inequality is
primitive Hodge-Riemann on the original X.

Extend ell as a rational linear functional to the entire
finite-dimensional H^1(U,H). Clear denominators on the
integral lattice modulo torsion and denote the resulting
integral charge by chi. Set t=chi(delta_b), a nonzero integer.
No value assigned to a vector outside L is used as a
geometric representative.

Let g:C->U be any finite etale cover of degree e and
Z_C an ACTUAL cycle family whose topological invariant
satisfies

    delta_Z = A g^* delta_b + 3^k eta

in the integral lattice modulo torsion, with eta integral.
Assume the cycle class restricts to zero on all smooth
fibers. Its finite proper trace is an actual cycle on Y_U,
so its Leray class is Tate, and lies in L: the weight
2p+2 part on Y_U is the image of H^(2p+2)(Y); strictness
and polarizable semisimplicity lift its Tate class.
As the lift has zero restriction on the smooth fibers,
it qualifies in the definition of L. Consequently

    0 = chi(Tr delta_Z)
      = A e t + 3^k chi(Tr eta).

In particular a hypothetical nonzero residual forces

    k <= v_3(A) + v_3(e) + v_3(t).                     (6)

If the same procedure is used on a smaller smooth open,
define the corresponding charge on that open by the
identical lift formula (the new removed fibers have the
proved algebraic support property). For a fixed open,
chi and t do not depend on the cover or cycle degree.

Thus to CONTRADICT this particular residual it suffices
to produce ONE actual geometric family with congruence
precision strictly exceeding the right side of (6).
No full orbit basis or exact Abel--Jacobi pointwise
matching is required. This is a stronger finite target
than asking for convergence of arbitrary approximate
cohomological packets. The integer t is computed by the
actual primitive period paired with the unit return;
all actual cycle degrees are allowed.

If a candidate actual family initially has nonzero even
fiber classes, they can be removed before this test:
on the smooth fibers the relevant even Hodge class is
the restriction of an algebraic class of M by weak and
hard Lefschetz and the lower-codimension blowup calculation.
For precision it is safest to carry out that correction
rationally, clear all denominators, and then perform the
specified integral congruence on the corrected family.
There is no assumption that this correction preserves an
unexamined mod-3 digit. The universal existence of a
family exceeding (6) remains the source problem.

### Local arithmetic kernel check

The exact finite charge inequality and its additive trace form are
now formalized in the EXISTING GSTNativeWorldtraceSourceReturn.lean,
as finite_trace_precision_bound and native_trace_detects_of_precision.
The two declaration bodies were checked standalone against the
pinned Lean 4.33.0-rc2 Mathlib cache; each axiom receipt was exactly
[propext, Classical.choice, Quot.sound]. The full imported module
and spine still require the GitHub CI check; the local cache does
not contain its atomic-annihilator and square-localization project
dependencies. This is an arithmetic kernel certificate only.

The reproducible Wolfram script gst-native-curve-trace-precision-check.wl
checked 1344 nonzero signed charge, cover degree, and scale triples.
Every valuation was exact: the product was divisible at the sum of
the three valuations and not at one greater. As a concrete scale
test from the prior Fermat plane example, the primitive integral
class 6[P]-h^2 has square 750; its valuation is 1. With scale 4,
cover degree 9, and requested precision 4, the signed product is
54 modulo 81, hence cannot vanish. That known algebraic example
is only a charge-size test, not a nonalgebraic source or residual.
