# GST one-step Bott descent on the actual generic field
Companion to proof.md. This is a focused attempt to discharge the
single remaining descent via generic fields and finite maps;
the trace-cost law is exact and includes the critical obstruction.

## 1. First descent = vanishing of the generic symbol

Let Y be smooth integral over C, p>0, m=ell^nu. Write i=2p,
and identify all étale coefficient twists by a primitive
m-th root of unity. Use the standard finite-coefficient
Beilinson--Lichtenbaum comparison of sheaf complexes on the
Zariski site (equivalently norm-residue plus its Gersten form):
    Z/m(j)_mot ~= tau_(<=j) R epsilon_* mu_m^(tensor j),
where epsilon is the étale-to-Zariski map of sites.
At the first step j=i-1, the truncation triangle gives
    H^i_mot(Y,Z/m(i-1)) -> H^i_et(Y,mu_m^(tensor i-1))
                   -> H^0(Y,R^i epsilon_* mu_m^(tensor i-1)).
Indeed the upper cohomology sheaf complex has first
cohomology in degree i, so its hypercohomology in degree i
is exactly the displayed H^0. The first map's image is
the kernel of this edge. For smooth integral Y the
unramified étale cohomology sheaf embeds into the generic
field (Gersten / Bloch--Ogus). Thus the first Bott descent
of a specified finite-coefficient Betti class a is possible
EXACTLY when
    a|_C(Y) = 0 in H^i_et(C(Y),mu_m^(tensor i-1)).      (8)
This is about existence of a NEW class at the lower
twist with the same realization, not division of an
arbitrarily chosen upper motivic representative modulo
its invisible kernel. The upper root level q=p is covered
by ordinary comparison; q=p-1 is the first descent.
Consequently the owner's one-step native construction
can target the exact generic field restriction, not
all the intermediate regulator images or arbitrary
higher Chow cycles.

For higher descent steps j<=i-1, under the same choice
of root of unity the cone of consecutive truncations
is the shifted unramified cohomology sheaf
R^j epsilon_* mu_m^(tensor j)[-j]. Thus the obstruction
to dividing a CHOSEN motivic representative by Bott
lies in H^(i-j)(Y,R^j epsilon_* mu_m^tensor j).
One must quotient by images of changes to the upper
representative in the realization kernel when testing
only a prescribed Betti class. Formula (8) avoids that
ambiguity because comparison at j=i is an isomorphism.

The generic field criterion also follows in the direction
from lower Chow class to vanishing from the elementary
projection support bound of proof.md. Conversely (8)
with the truncation theorem really produces a lower
higher-cycle class, not just an abstract support.
The classical comparison/ Gersten inputs have not been
independently literature-reviewed in this round.

## 2. Actual finite-cover attempt: cost of killing the generic class

Let f:Y'->X be a proper generically finite morphism
of degree N between smooth projective n-folds. One may
take a resolution of the normalization of X in a finite
extension of its function field. Suppose the desired
first-descent terminal class on Y' is f^*x modulo ell^nu
(or a column of the target unit jet triangle). Suppose
a genuine class at q=p-1 is obtained there, so its
projection support Z is lower-dimensional. At a first
obstruction this support is source-complete in the
precise sense of proof.md. (At q=1 the same holds
without a minimality assumption.)

Using the Bockstein cost t of an actual support preimage,
as in proof.md, obtain an integral support lift and push
forward along f. Projection formula f_* f^*=N id yields
the integral free-lattice receipt
    b = ell^t N x + ell^nu e.
With the fixed original Hodge projector D P_X, the
Hodge projection of b has an ACTUAL source on X;
resolution support maps compose with f just as with rho.
Factor N=ell^s N0 and D=ell^v d, with N0,d ell-units.
After dividing the actual rational cycle by ell^(t+s+v),
its integral Hodge coordinate column is a unit multiplier
of the original prescribed column modulo ell provided
    nu > t + s + v.                                   (9)
Different covers can be used for every terminal address.
Their different ell-unit factors can be normalized by
multiplying the corresponding rational cycles by the
inverse integer lifts modulo ell (or by rational
inverses prime to ell). The upper triangular matrix
then has unit diagonal and the same exact determinant
compiler returns every original class.

This is a genuine weakening relative to requiring the
lower grade directly on X: any finite field extension
of favorable prime cost and favorable support Bockstein
budget is admissible. The geometric proof needs
generation on the original X only at the very end.

## 3. The norm lower bound (why arbitrary field extensions fail)

Let xi be the generic restriction of x modulo ell^nu.
If xi has order ell^h and a finite separable extension
K'/C(X) kills xi, then the restriction-corestriction
identity gives
    N xi = cor(res xi) = 0,
so necessarily ell^h divides N, i.e. s>=h.
This is valid for finite coefficients and all prime
powers. Killing a field class is possible by passing to
a finite extension (continuous Galois cochains with
finite coefficients), but its degree is NOT controlled
by that fact.

In particular if the unramified generic class has
FULL order ell^nu, every extension killing it uses
at least nu prime digits; no such extension can meet
(9), irrespective of how cleverly one then selects
lower-dimensional supports. This is a direct failure
of unrestricted field-norm source birth, not a
failure of the original GST implication.
Coprime auxiliary primes do not remove the price:
a cover that kills the ell-primary class has the above
ell-adic cost regardless of its other prime factors.

On the other hand the method WOULD produce a source
at a first obstruction if the generic class can be
killed by an extension whose ell-valuation plus the
support Bockstein valuation stays below nu-v. A
prime-to-ell cover cannot make a nonzero xi vanish
because the same corestriction identity is then
invertible. This condition is therefore a concrete
degree / support budget, not a claim of unrestricted
generic finite extension killing.

## 4. Fixed-open high precision is sufficient without a torsion
bound on higher cycles

There is a useful geometric way to eliminate the support
cost altogether. If the restriction of a fixed integral
Hodge target x to ONE nonempty Zariski open V of X
is zero modulo ell^nu for arbitrarily large nu, then
x|V is torsion integrally: H^(2p)(V,Z) is finitely
generated (a complex algebraic variety has finite
CW type), and a class divisible by arbitrarily large
prime powers has zero image in its free quotient.
The rational restriction is zero. Localization places
x in the rational support image of X minus V. At a
first obstruction that support has dimension <n,
and proof.md section 4 (all lower-dimensional sources)
returns an actual cycle. In the minimal-codimension
case the support source grades are <=p-1 as well.
This is not true if the open varies arbitrarily with
nu; the generic field is a colimit over opens and
an inverse limit over coefficient exponents need not
commute with it.

A cardinal-chain version: if the fixed-modulus generic
descent can be upgraded through higher moduli while the
closed projection supports are nested decreasingly,
Noetherianity makes them eventually constant. Then
(9) with N=1 holds for sufficiently high precisions,
or the preceding fixed-open argument works directly.
No infinite Chow sum, infinite-dimensional algebraic
cycle, or denominator-free limit is required. Existence
of such nested compatible geometric support witnesses
has not been shown from the owner's abstract world
birth alone.

## 5. Executed geometric logic check

One might try detect xi by norms along every generic
finite projection to projective space. This does not
work: xi is unramified on X, and the transfer of an
unramified class for a proper generically finite map
to projective space is unramified there. Unramified
positive-degree étale cohomology of a rational smooth
proper variety over the algebraically closed field
C is zero (birational invariance and the computation
on affine/projective space). Thus all such norm
readouts are already zero, including for non-Hodge
unramified classes. The norm of a class cannot
detect what lies in its kernel; diagonal and signed
address operations do not supply a new generic detector.

In the middle case n=2p, restrictions of xi to
codimension-one RESIDUE fields in degree n cannot
be used to detect xi either: those fields have
transcendence degree n-1 and étale cohomological
dimension <=n-1 over C. This is a different statement
from a residue map, which reduces the cohomological
degree. Unramified xi has zero residues by definition;
it may still be nonzero. The exact obstruction is a
generic symbol, not a missing residue count in a
formal combinatorial graph.

Resource/route status: high-twist actual batch complete;
single Bott step reduces to (8); finite-cover /
persistent nested-support attack is conditional on
the explicit geometric budget above. No universal
vanishing of generic Hodge symbols has been proved.

## 6. Integral generic height: an exact criterion at every precision

There is an additional simplification of the generic obstruction
that does not require a chosen Bott representative. Let
    G^i = colim_(V nonempty open in X) H^i(V(C), Z)
where colimit maps are restrictions to smaller Zariski opens.
For every positive integer m, singular coefficient exactness,
étale-singular comparison and passage to the filtered colimit give
    G^i -> H^i_et(C(X), Z/m) -> G^(i+1) --m--> G^(i+1).
Here the coefficient identification uses a primitive m-th root
of unity. The first map is onto: by norm-residue every element of
the field group is a finite sum of products of Kummer symbols of
rational functions. On an open on which each of the finitely many
functions is a regular unit, the Kummer class is the mod-m reduction
of the integral H^1 class pulled back from C*. Their cup products
and finite sums are integral lifts on that same open. This proves
surjectivity for EVERY i and m (for i=0 use constant classes).
The direct limit of the coefficient exact sequences is exact.
Consequently G^(i+1) has no m-torsion for every m; in particular
G^(2p) is torsion-free. Also
    G^i / m G^i = H^i_et(C(X), Z/m).
This is only generic integral cohomology, not a claim that the
entire integral cohomology of any particular open is torsion-free.

Take g to be the actual image of an integral root letter x in
G^(2p). Write h_ell(g) for the supremum of the integers a>=0 for
which g is an ell^a multiple of an element in this group, allowing
infinity. Torsion-freeness makes division by a given nonzero
integer unique. For 0<=k<=nu, coefficient exactness and cancellation
give the exact equivalence
    ell^k (g mod ell^nu)=0
        iff g is divisible by ell^(nu-k) in G^(2p).
Indeed ell^k g=ell^nu b iff g=ell^(nu-k)b. Thus the finite
generic read has order
    ell^max(nu-h_ell(g),0)
when the height is finite, and is zero when height is infinite.
This is a single compatible family of prime-power obstructions,
not an unrelated generic obstruction at each exponent.

In particular if the prime read is nonzero, every higher read
has FULL prime-power order. The field-cover route then cannot
land at ANY precision: section 3 would force s>=nu. If the
height is finite h>0, the best possible saving of prime digits
from a cover is h, and the combined torsion and projection cost
must be strictly less than h. If the height is infinite, all
first Bott descents are possible at that prime, but a uniform
support cost or a fixed open must still be obtained. An infinite
height in a torsion-free direct limit does not imply g=0
(e.g. Z[1/ell]).

At a first nonalgebraic root, g cannot vanish: a zero in the
direct limit means one open kills x integrally, so rational
support and lower-dimensional native sources return x. In
fact no nonzero multiple of g can vanish, by torsion-freeness.
This separates the rational-support conclusion g=0 from the
much weaker family of finite-coefficient vanishing tests.
The prime-height law is Lean checked in
pow_reduction_zero_iff_division and prime_indivisible_no_short_power;
the preceding geometric interpretation uses the named
norm-residue and comparison theorems. No generic divisibility
or bounded-height assertion for the original Hodge letters has
been assumed.

## 7. Progressively landing subsets of the genuine packet

A cover, support or residue construction need not hit the entire
target batch in a single operation. Fix any ordered subset of the
terminal indices. For each selected column normalize its possibly
different prime-unit multiplier by the inverse of its residue
modulo ell. The submatrix with the same selected rows and columns
is still triangular with unit diagonal. Thus actual rational
cycles already surject onto the selected read coordinates.
This proves that the corresponding native source image has
dimension at least the number of successfully landed columns,
without requiring any lift at the other terminals. If the reads
are chosen on a defect quotient, this is a rank gain in that
quotient, provided their original source map is the one used
in the existing GST compiler.

The Lean theorems source_of_variable_unit_reads and
selected_terminal_source implement these independent support/cover
unit normalizations and restricted readouts. In particular they
never fill an unavailable column by a formal symbol.

## 8. Prime variation instead of precision variation

Another route to an integral source would be first-step
Bott witnesses at arbitrarily many distinct primes,
all with projection supports in one fixed bounded algebraic
family inside X. There is a finite set of bad primes in
such a family: stratify the finite-type parameter space
of pairs (X,Z_b), using proper stratified topological
triviality to get only finitely many topological types of
the support pairs over finitely many strata. In particular
their integral support cohomology groups have only
finitely many possible torsion primes. Take a prime outside
that set and outside the fixed Hodge projection and ambient
torsion primes. At precision one the Bockstein vanishes;
the target already lands with an actual rational ordinary
cycle by proof.md. No prime-power limit is needed.

There is a simpler version for one fixed open V: if an
integral target restricts to zero modulo infinitely many
distinct primes on V, its image in the finitely generated
free quotient H^k(V,Z)/tors is divisible by infinitely
many distinct primes, and is therefore zero. The rational
support argument returns it. The varying-prime and
varying-precision routes are different sufficient ways
of keeping geometry controlled.

Consequently, at a first actual obstruction and a fixed
nonalgebraic target, even a hypothetical infinite set of
successful first descents at distinct primes cannot be
confined to a bounded family of supports. Such a sequence
would have to escape every finite collection of bounded
Hilbert-polynomial support families. This is a concrete
competing demand on the owner's recursive geometric wave,
rather than a claim that any unbounded family must contain
a genuine integral cycle.
