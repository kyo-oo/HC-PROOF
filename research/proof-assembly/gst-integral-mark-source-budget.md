# Finite detector budgets for bounded integral primitive markings

Base 0be5b98612709cfe9fba03590ee3f9c53c0a01fb.
This route tests the proposed correction to the unbounded rational
mark example in the December 8 proof-round handoff. The agreed
target remains actual original-X primitive source existence.

Let f:X->S be a smooth projective family of connected 2p-folds
over a complex finite-type base, with relatively very ample H.
Fix an integer K>0. Write h=c_1(H), and consider all pairs
(s,alpha) with alpha a nonzero integral primitive middle Hodge
class modulo torsion and 0<(-1)^p integral alpha^2<=K.

## 1. Finite algebraic parameter variety including the marking

Stratify S into finitely many smooth locally closed strata.
On each stratum the torsion-free integral kernel of multiplication
by h in degree 2p is a polarizable integral variation of Hodge
structure. Its polarization on the real Tate classes is
Q(alpha,alpha)=(-1)^p integral alpha^2, positive definite by
Hodge--Riemann. If a polarization convention requires an overall
positive normalization, multiply the norm cutoff by that constant.

Cattani--Deligne--Kaplan, On the Locus of Hodge Classes, Theorem 1.1
(JAMS 8 (1995), pp. 483--506, DOI 10.2307/2152824), proves that
the bounded-norm integral Hodge marking space is algebraic and
finite over each stratum. This is the bounded-norm statement for
the integral variation itself, not merely algebraicity of the image
of one analytic Hodge branch. Remove the zero section, which is
open and closed since zero is a separate branch in a local system.
Call the disjoint union of the remaining finite-type spaces M_K.
By definition it carries the tautological integral flat marking
on the pulled-back local system, also at singular points of M_K.

## 2. A finite-family source budget is equivalent to one generic source
per marking component

For an irreducible component T of M_K, call a marked point
detectable if an actual effective p-dimensional algebraic cycle
pairs nontrivially with alpha. A signed rational detector implies
an integral effective one: one of its integral components has
nonzero period.

For any Hilbert polynomial P with degree p, the corresponding
relative Hilbert scheme on X_T is projective over T, with finitely
many connected components. The fundamental p-cycle of the universal
flat subscheme, with its top-dimensional scheme multiplicities,
has locally constant Betti class in the pulled-back local system.
Hence its pairing with the tautological mark is constant on each
connected component. Restrict to those components with nonzero
pairing. Their images are closed algebraic subsets of T. Every
integral p-subvariety occurs in a Hilbert scheme indexed by its
Hilbert polynomial. It follows that the detectable locus is the
union of these images over a countable set of P.

The following three conditions are equivalent:

1. One component of one such Hilbert scheme has image T and
   nonzero marked period.
2. Some nonempty analytic open subset of the smooth part of T
   consists of detectable points.
3. Every point of T has an effective detector of degree <=B_T
   for one finite bound B_T.

(1) implies (3) by properness, with B_T the degree of the fixed
Hilbert polynomial (its leading coefficient times p factorial).
The effective detector at special points can be a nonreduced
or reducible fundamental cycle. Taking a detecting component
cannot increase the degree. (3) implies (2). For (2) implies
(1), if all the image subsets were proper, they would have no
interior in the analytic open. A coordinate ball in the smooth
locus is a Baire space. A countable union of those closed
nowhere dense subsets cannot cover it. If T is a point, the
argument reduces to the existence of that one detector.

Thus there is a dichotomy on T. Either one fixed Hilbert
polynomial supplies nonzero detection at every point, or
detectable points lie in a countable union of proper algebraic
subsets. The latter union may be Zariski dense. The proof
does not replace the open-set hypothesis by density.

Since M_K has finitely many irreducible components over the
finitely many strata, if the generic source condition holds
on every component then there is a SINGLE degree bound B
for all the marked points in the family, obtained as
max_T B_T. In particular pointwise rational Hodge
algebraicity on the family would imply such a bound.

## 3. Bounded projective families and scope

The preceding result applies across all smooth connected
embedded varieties with fixed dimension and Hilbert polynomial
as follows. Their degree d is fixed. In their linear span a
nondegenerate irreducible n-fold has degree at least
codimension+1, by successive general hyperplane sections
down to the standard degree bound for a nondegenerate curve
or finite linear section. Thus its linear span has dimension
at most n+d-1. Place every such span in a fixed projective
space of that dimension. The finite-type Hilbert scheme
with the fixed Hilbert polynomial and its smooth-fiber locus
supply the family above (then stratify the base smooth).
It follows that a bound depending on the embedded Hilbert
polynomial and integral polarization norm exists if the
marked family has the generic sources of section 2.

For rational markings with a uniform denominator bound,
clear a common denominator first, multiplying K by its
square. Without that restriction the mark need not belong
to any one M_K after integral normalization. The fixed
rational-square, unbounded-denominator examples in the
saved proof-round handoff therefore do not contradict
this theorem.

The result identifies exactly where one can use a compact
degree budget in the arithmetic source route. CDK supplies
finitely many algebraic marking components at each norm
cutoff. It supplies no actual generic source point on any
component. A proof of sources on a merely dense set of CM
or arithmetic special points would still require dominance
of an actual Hilbert component or another independent return.
Evidence is a mathematical derivation with the named CDK
input, self-reviewed at the pinned revision.
