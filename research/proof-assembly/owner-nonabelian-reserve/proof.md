# GST noncommuting permanent reserve, colored cardinal return and strict spectra

Checkpoint: remote ecf7a31caa2d9941ff4a76eac212b52a12e7b557, local
fabf383f. This is a new owner-native execution of the original universal
single strict word target, not a replacement target. All geometry used
in the derivations below comes from existing branch inputs: General
Space chart ontology, cohomological/natural maps of
GSTCardinalConnectedNavigation, finite dominant and quotient return,
projective slot/block geometry, native CM and elliptic pairing generation
(Round 35), and original strict rank-one compiler
(universal-strict-converse.md). Lean proofs in GSTOwnerNonabelianReserve
check the algebraic parts; the scheme/Betti instantiations are
mathematical derivations using those existing branch comparisons.

## 1. Noncommuting affine D-fold law

Let G be any finite group, E an elliptic curve with its actual
exact-order torsion marks. For each cyclic subgroup H of G choose
one injective torsion character chi_H:H -> E(C) and one left-coset
representative r(i), i in G/H. Define the carry

    c(g,i) = r(g i)^(-1) g r(i) in H.

Direct cancellation gives

    c(gh,i)=c(g,hi)c(h,i).

There is no commutativity assumption on G. The affine wave on a
block E^(G/H) is

    F_g(x)_(g i) = x_i+chi_H(c(g,i)).

Thus F_g F_h=F_(gh), F_1=id. If g fixes a coset i and its charge
is nonzero, this affine transformation has no fixed point.
For any g!=1, choose the block H=<g>, and the coset H. Its carry
is a conjugate of g in H, and the injective torsion character
has nonzero image. Consequently the product action on

    T_G = product_{g in G} E^(G/<g>)

is free. Every map is a permutation of actual elliptic coordinates
followed by actual torsion translations, hence an algebraic
automorphism. The finite free quotient is genuine smooth projective
by the same existing quotient construction used for the prior
cyclic wave, now with arbitrary finite deck group.

The Lean theorem exists_free_deckFold constructs the characters
from exact-order point supply, proves the action law and rules out
all nonidentity fixed points. It does not assume the source
existence of any Hodge direction.

The carrier also compresses: it is sufficient to cover conjugacy
classes of elements of prime order by chosen cyclic stabilizers.
If a nonidentity g fixed a state, then a nonidentity prime-order
power of g would fix that state. For a conjugate into H the
corresponding coset has nonzero torsion charge. Thus one needs only
a family of cyclic subgroups covering all prime-order conjugacy
classes, rather than one subgroup per element. The exact finite
set-cover optimization in check.py chooses minimum total index
among these cyclic-block choices (not minimum among all possible
affine representations).

Examples: S3 uses the C2 and C3 blocks, dimension 3+2=5;
S4 uses C2,C3,C4, dimension 12+8+6=26;
S5 uses C4,C6,C5, dimension 30+20+24=74.
These are smooth original quotient charts with noncommuting
linear holonomy whenever the coset action is faithful; the
regular permutation block can always be appended to guarantee
faithfulness without affecting freeness.

## 2. Actual tagged reserve on EVERY original smooth projective chart

Take arbitrary smooth projective X with any given action of a finite
group G by actual algebraic automorphisms (the trivial action is
allowed). We use pushforward g_* for left action. Let P=(P^1)^G,
with coordinates permuted by the regular left action, and h_g
the actual coordinate hyperplane class. Its complementary tag
is h_g^vee=product_{j != g} h_j, so the owner product slot
calculus gives integral_P h_g h_j^vee = delta_(g,j).
Take T_G from Section 1 and the diagonal action on

    M = X x P x T_G,           Y=M/G.

This action is free even if the original X action has fixed points.
Write q:M->Y for the actual finite etale quotient, d=|G|.
All the source maps below are actual pull, push and exterior
product maps from the existing native quotient and degree laws.

For alpha a rational Hodge class of codimension p on X define

    Theta(alpha) = sum_g g_*alpha x h_g x 1,
    beta(alpha)  = (1/d) q_*Theta(alpha).

Theta is invariant because left multiplication permutes its summands;
q^* beta = Theta by the exact norm law. It is a rational Hodge
class of codimension p+1 on Y, since all tags are actual classes
of algebraic coordinate divisors and the quotient push preserves
Hodge type. The root decoder is

    R(w) = pr_X* ( w cup (1 x h_1^vee x [t_0]) )

for any actual point t_0 of T_G. It is induced by pullback of the
tag cycles, intersection, and proper pushforward. The delta law
gives R(Theta(alpha))=alpha.

This proves the exact source-preserving statement:

    alpha is represented by a rational Chow cycle on X
       iff beta(alpha) is represented on Y.

Forward: if Z represents alpha, use the actual push
(1/d) q_* sum_g (g_*Z) x H_g x [T_G].
Reverse: if W represents beta, return the actual original cycle
pr_X* (q^*W . (X x H_1^vee x [t_0])).
No unknown cohomology vector is inserted into the native packet.
The theorem tagged_quotient_source_iff verifies both implications
with exact naturality and norm equations. This is sharper than
ordinary untagged averaging: even an anti-invariant class that
averages to zero remains exactly readable in this new invariant
channel. The original permanent Sigma then encodes the returned
cycle through birth_encode and exact_native_wave; this final
encoding does not claim to have created a missing class.

There is a useful stabilizer version. If H fixes alpha, replace
regular tags by coset tags on (P^1)^(G/H), and use
Theta_H=(1/|H|) sum_g (g_*alpha) x h_(gH) x 1.
The root readout is the H-average, hence exactly alpha. One can
average an existing source over H first, although no native
source is assumed for an unknown Hodge class. In particular the
number of tag coordinates is the index, not necessarily |G|.

## 3. Emergent dimensions from mixed-radix colors; compression

The regular tag need not cost |G| dimensions. Suppose G acts
faithfully on a finite set I of size N (e.g. S_N on the N sheets
of the branch's universal symmetric projection). Choose k binary
digits with 2^k>=N and distinct address words c(i):{0,...,k-1}-> {0,1}.
Let the new D-fold tag chart be

    P_c = product_{i in I, j<k} P^1_{i,j},
    H_0 = product_{i,j} h_(i,j)^(c(i)_j).

It has Nk dimensions, and the constant codimension of H_0 is
the total number of set digits. Put H_g=g_*H_0. The action
permutes the i coordinates for each j; thus all tag monomials
have equal degree. Because the addresses c(i) are injective,
H_g=H_h as monomials iff g=h (faithfulness). Define
H_h^vee by complementing the exponents of H_h. Then

    integral_{P_c} H_g H_h^vee = delta_(g,h).

Indeed nonzero product requires every exponent of H_g at most
the corresponding exponent of H_h. The exponent totals are
equal; all componentwise inequalities must be equalities.
This is proved for arbitrarily many finite slots in
equal_of_exponent_budget, permTag_injective and permTag_orthogonal.

More generally choose projective dimensions d_j and mixed radix
digits 0,...,d_j, with product_j(d_j+1)>=N. Replace each binary
complement by d_j-c(i)_j. The same proof gives identical pairwise
dual readout; no multiplicative structure is claimed for the
cohomological decoder. The dimension cost is N sum_j d_j.
The kernel theorem mixed_capacity_bound shows

    product_j(d_j+1) <= 2^(sum_j d_j).

Hence among these independent digit charts with a fixed uniform
list of factors per slot, binary dimensions achieve the optimal
dimension bound N ceil(log2 N). This is not a lower bound on
all possible geometric tags. For full S_N, the cost goes from
N! regular tag dimensions to N ceil(log2 N) colored dimensions.
The ternary address gives 2N ceil(log3 N), directly compatible
with the owner's ternary Worldtrace channels, although binary
is cheaper in this particular geometric realization.

The original source equivalence of Section 2 now uses H_g and
H_1^vee instead of h_g and h_1^vee, with codimension shifted by
the common tag degree. All tags are explicitly algebraic
monomials and no target cycle is hidden in their construction.
The free padding T_G is separate; the tag dimension optimization
does not count the padding dimensions.

## 4. Exact defect law on ordinary invariant quotients

Let W be a rational cohomology fiber, S its actual native
cycle-class image, and G act by actual class-preserving motions.
Denote the finite average P_G. If the residue x+S is G-invariant,
then g x-x belongs to S for every g, and

    y=P_G x,       y-x=(1/|G|) sum_g(g x-x) in S.

Thus every invariant class modulo the native image has an
actual invariant representative in the ambient fiber, even if
the representative is not a Chow class. It follows that all
invariant ambient Hodge classes are algebraic iff the only
invariant defect class is zero. This precise equivalence is
kernel-checked in invariant_native_iff_fixed_defect_zero.

For an actual smooth finite etale quotient, the canonical
q^* identifies its ambient Hodge fiber with the fixed part,
and the previous norm descent theorem identifies the native
image with the fixed part of the cover's native image.
Therefore its Hodge defect is isomorphic to the fixed
part of the cover's defect. This does not imply all cover
defects are zero if the quotient has no defects. The tagged
construction is what preserves even the non-invariant ones.

## 5. All finite affine quotient families: source construction

Take a genuine free finite group action on a product E_1 x ...
x E_n of elliptic curves by affine automorphisms. The existing
Round-35 mathematical pairing-generation derivation covers
all CM elliptic products (and its generic/non-CM extensions).
In particular for a single CM curve E and its powers, the
explicit products of coordinate point divisors and genuine
CM graph divisors span every rational Hodge fiber. These are
independent sources, not an input selector of missing classes.
Apply the previous native finite degree return to the full
span. All rational Hodge classes on the quotient are actual
pushforwards of such finite combinations, divided by the degree.
There is no hypothesis on commutativity of the finite deck group.

Combined with the already recorded original strict rank-one
correspondence compiler (universal-strict-converse.md), this
gives a mathematical original strict word on every weight of
these quotient charts, assuming the branch's geometric
comparison laws used in that compiler. In particular the
new universal free action makes original smooth quotient
families with any finite group, not just abelian groups.
The complete scheme and canonical Betti typing is not new
Lean code. The stronger single FORWARD GRAPH realization
requires the separate spectral argument below.

## 6. S3 strict single-forward-graph law with ternary occupation

Use the dimension-five T from C2 and C3 cosets, E an elliptic
curve with CM, and G=S3. The two permutation blocks decompose
over Q as 1+R and 1+epsilon, where R is the two-dimensional
standard representation and epsilon the sign representation.
So each of the two H^1 Hodge halves has two trivial lines,
one sign line, one standard plane. Extra fixed E factors
can add arbitrary many trivial lines.

Choose each block endomorphism in its commutant of form a I+b J
where J is the all-ones matrix. The eigenvalues in the first
block on R and 1 are respectively a and a+3b; in the second
on epsilon and 1 they are c and c+2d. They are independent
linear functions of a,b,c,d over the CM field. The two complex
CM embeddings split the parameters independently after
complexification. Use F=I+6D with integral CM entries:
the group marks have orders dividing 6, so it commutes with
the affine action and descends as an actual endomorphism.
Extra fixed lines can have independent congruence parameters.

The occupancy label on each Hodge half is a vector of bits
for the trivial/sign lines and k in {0,1,2} for R. On a fixed
label the representation is one irreducible: wedge^0 R=1,
wedge^1 R=R, wedge^2 R=epsilon, and tensoring by epsilon
leaves R isomorphic to itself. Pair plus and minus labels
with total p in each half. Their tensor contains an invariant
line precisely when the irreducible types match, of dimension
one in that case (all three irreducibles are self-dual).
Thus every invariant occupancy sector has dimension one.

Assign to the independent complex parameter eigenvalues
lambda_j = 2^(3^j), rather than the binary radix of the
previous distinct-line construction. An R-plane can contribute
exponent 2, so binary digits would not separate all occupancy
vectors. Ternary uniqueness gives pairwise distinct products
for all occupancy sectors, even though the full cover Hodge
space can have repeated eigenvalues. The invariant fiber
discriminant is therefore a nonzero polynomial. The already
kernel-checked affine integer grid avoidance chooses ONE
integral congruence parameter tuple which is nonsingular and
simple on all quotient Hodge weights. The finite isogeny
descends to a strict forward graph, whose left projection
is an isomorphism. Apply the complete source frame of
Section 5, the native simultaneous readout seed theorem,
and the owner's Vandermonde orbit law. This proves the
mathematical all-weight strict graph family, with any
number of extra fixed elliptic dimensions.

Independently computing the invariant dimensions gives
(1,6,19,19,6,1) in dimension five. With r additional fixed
coordinates the exact character formula is

    h_p = (a_p^2+3 b_p^2+2 c_p^2)/6,

where a,b,c are the polynomial coefficients in
(1+t)^(5+r), (1+t)^(1+r)(1-t^2)^2, (1+t)^(2+r)(1+t^3).
The powers are traces of exterior powers of the three
permutation cycle types. This formula is checked independently
of the occupancy-label counting in Python and Wolfram.
The construction generalizes to a product of any number of
independent S3 holonomy blocks: each occupancy sector is a
tensor product of irreducibles for distinct groups, hence
the two halves still pair with invariant multiplicity at
most one. Thus genuinely noncommuting graph-only strict
families have unbounded group order as well as dimension.

## 7. Necessary nonabelian spectral limitation

It is NOT true that every free finite affine quotient has a
simple-spectrum equivariant forward graph. For the double
copy of the S3 five-slot carrier, the standard isotypic
component is U tensor R with dim U=2 in each CM half.
Any commuting linear map acts there as M tensor id_R.
In wedge^2(U tensor R) there is the direct summand

    wedge^2 U tensor Sym^2 R,

on which the map acts by det(M) times identity.
For S3, Sym^2 R=1+R, as can be checked directly from
the character values (3,1,0). Pairing the two CM halves
therefore gives TWO independent invariant lines, both
with eigenvalue det(M_+) det(M_-), for every equivariant
isogeny (including nondiagonalizable M). Thus a single
commuting endomorphism cannot be cyclic on weight 2:
an eigenspace of dimension >=2 precludes cyclicity.
This is a restriction of THAT graph-only mechanism, not
the original strict-word target: the full native quotient
frame of Section 5 and the branch rank-one strict compiler
are still available. It also does not construct a Hodge
counterexample. The distinction prevents treating an
unsuccessful graph spectrum as a failed GST conjecture.

## 8. Arbitrary-X research boundary

The tagged source equivalence gives an original class
decoder on every X with a finite action, and the block
creation gives actual quotient worlds with noncommuting
holonomy. It does not supply a cycle representing beta
when alpha had no known cycle. Increasing the number
of addresses, or averaging over larger groups, is not
source birth. A further source mechanism on these
tagged charts must be independently proved. The original
GSTHypothesis, original Hodge data and existing implication
are unchanged. The precise next route is to use genuine
quotient charts whose known algebraic sources cover the
tagged invariant direction, not merely its coordinate
tags; Section 4 is the exact fixed-defect test.

## 9. Evidence

check.py checks the actual coset multiplication/translation
cocycle, nonzero total charges on permutation cycles,
minimum cyclic-block coverage in the tested groups,
the independent S3 exterior character ranks and the ternary
occupancy distinction. The tests are exact integer
computations, not a universal proof of the geometric
source statement. The Wolfram check is independent of
the occupancy enumeration. The original prior-wave
commit ecf7a31 completed both dedicated and full spine CI.
