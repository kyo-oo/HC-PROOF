# GST local deformation test: full source rank without global Sebastiani-Thom

Base: 152d86a976264b93c13828ba31daf78e5ce0a534.
This is a second proof of the source-closure result in
`gst-split-binary-monodromy-join.md`, with fewer external geometric
inputs. It replaces the global monodromy/Thom-Sebastiani step by an
explicit first-order rational Hodge test at a Fermat specialization.
The algebraic join and original-X return remain exactly the same.

## 1. Infinitesimal Hodge obstruction in independent coordinate blocks

Let X_0 be the degree-d Fermat hypersurface of dimension 2p,
with 2p+2 coordinates grouped into p+1 pairs. It is a parameter
of the smooth split-binary family (choose the roots of x^d+y^d
in each block, up to the fixed monic order). Let R be its
Jacobian ring

    R=C[x_0,y_0,...,x_p,y_p]/(x_0^(d-1),y_0^(d-1),...).

For d=2 the whole primitive rank is one, so assume d>=3.
The Griffiths residue description of H^(p,p)_prim is
R_((p+1)(d-2)). Its basis is indexed by tuples
(a_0,b_0,...,a_p,b_p), where 1<=a_j,b_j<=d-1 and
sum_j(a_j+b_j)=(p+1)d. The monomial numerator is
product_j x_j^(a_j-1)y_j^(b_j-1). The corresponding
primitive cohomology character is the tuple itself;
the shift by one in each coordinate comes from the
projective volume form. All these character lines
are one-dimensional, by the residue description.

A first-order deformation F_t=F_0+tG differentiates
its residue representative by

    d/dt at 0 Res(M Omega / F_t^(p+1))
       = -(p+1) Res(M G Omega / F_0^(p+2)).

Modulo the higher Hodge filtration this identifies the
infinitesimal variation H^(p,p)_prim -> H^(p-1,p+1)_prim
with multiplication by G in the Jacobian ring. More
precisely this is the second fundamental form of the
Hodge subbundle F^p; a flat local section remaining of
Hodge type (p,p) has zero image for every allowed G.
The only external Hodge-theoretic input here is the
classical residue description and its first derivative,
not a theorem about algebraic cycles.

The monic binary-block family has all directions
G_(j,k)=x_j^(d-k)y_j^k, 0<=k<=d-1. For the monomial
associated to a given character, multiplication survives
in R precisely when

     a_j+1 <= k <= d-b_j-1.                         (1)

The condition comes directly from the two exponents in
block j having to stay at most d-2. In particular all
surviving directions satisfy 2<=k<=d-2, so that they
are allowed monic deformations, not removed coordinate
directions. A nonzero surviving product is nonzero in
the Hodge quotient. It exists if and only if

     a_j+b_j <= d-2.                                (2)

For any fixed (j,k), multiplication sends distinct
surviving monomials to distinct monomials, and hence
there is no possible cancellation among them in a vector
with arbitrary complex coefficients. Therefore every
rational class in the common kernel of these independent
first derivatives has every nonzero character component
satisfying a_j+b_j>=d-1 for every j.

## 2. Rationality gives EXACT stable source sectors

The diagonal coordinate scalings are actual algebraic
automorphisms of the Fermat variety. Their character
projectors are defined over Q(zeta_d). A rational vector
has Galois-conjugate components, so if its component at
(a_0,b_0,...,a_p,b_p) is nonzero, then so is its component
at the tuple obtained by multiplying all entries by any
unit u modulo d and taking least positive residues.
A rational Hodge vector has all of these components of
type (p,p), because the geometric projectors preserve
Hodge type. Thus the common-kernel condition above
requires for every j and every u

    [u a_j]_d + [u b_j]_d >= d-1.                    (3)

Replacing u by -u shows that the same sum is also <=d+1.
Consequently

    [u a_j]_d + [u b_j]_d in {d-1,d,d+1}              (4)

for all j,u. Conversely (4) makes every independent
first derivative zero, by (1). This is an EXACT
character-ring test on the rational Hodge space at X_0.

Write c_j=a_j+b_j mod d, the character of simultaneous
block scaling. If c_j=0 then its least-residue sums
are always d. If c_j is nonzero but satisfies (4), all
units must send it into {1,-1} modulo d. Taking u=1
first requires c_j=+1 or -1 and hence c_j is a unit.
The unit group can have at most two elements in this
case, which for d>=3 occurs precisely at d=3,4,6.
Conversely a pair with sum character +/-1 at those degrees
has actual residue sum d+1 or d-1, respectively, because
its entries have sum in [2,2d-2]. Under any unit the
sign is either kept or flipped. Its sum is always in (4).

Thus for every d outside {3,4,6} the rational common
kernel consists exactly of the all-zero block sector;
its dimension is (d-1)^(p+1), since in each block the
pairs with sum d are the d-1 inverse pairs.
For d=3,4,6, the remaining block characters are 0,+1,-1,
and the total middle Hodge-degree constraint says the
number of +1 blocks equals the number of -1 blocks.
A zero block has d-1 pairs, each +/-1 block has d-2.
The rational dimension is therefore exactly

    sum_(r=0..floor((p+1)/2)) binom(p+1,2r) binom(2r,r)
         (d-1)^(p+1-2r)(d-2)^(2r).                  (5)

This subspace is rational: its complete set of character
lines is Galois stable. Notice that the proof did not
need a claim that the Hodge classes were individually
monodromy invariant in the entire family, or a claim
about irreducibility of any transcendental sector.

## 3. From the fixed Fermat calculation to the entire very-general fiber

On the connected smooth split-binary parameter space,
for each rational flat section the Hodge locus is analytic.
Discard the countably many proper loci in a countable
covering of connected coordinate neighborhoods (or use
the standard algebraic Hodge-locus theorem). At any
remaining parameter, each rational Hodge class extends
locally as a Hodge flat section. By analytic continuation
on the universal cover (the vanishing of its holomorphic
projection to the quotient by F^p), this extends along
any path to the Fermat parameter X_0 and remains Hodge
in a neighborhood there. Thus transport of any rational
Hodge class on a very-general fiber injects into the
common kernel computed above. In particular the Hodge
space has dimension at most the number in Section 2.
There is no appeal to specialization of an arbitrary
algebraic cycle or algebraicity of an arbitrary Hodge locus.

On the other hand, the algebraic join construction yields
that many independent ACTUAL algebraic classes on every
fiber, not merely on X_0: join primitive root differences
for zero blocks, and actual divisors on smooth paired
surfaces for (+1,-1) blocks in degrees 3,4,6. The
Griffiths residue computation for the surface gives its
whole pair sector Hodge type (1,1) and rationality exactly
as in the base note. The join map is injective by its
intersection pairing. The dimension of each character
sector is the same as calculated in the base note; it
can be read directly from the tensor of binary Jacobian
complete intersections and the projective volume weights,
without any Milnor-fiber isomorphism.

The upper and lower bounds agree. Hence every rational
primitive Hodge class on every very-general split-binary
fiber is an actual rational algebraic class. This is a
complete independent derivation of the source-space equality
using only local deformation and exact source joins.
All other Hodge classes are ambient, and the original
GST strict compiler applies on the same X as before.

## 4. Genuinely varying Hodge structure without monodromy

When d>=4 the infinitesimal variation at the Fermat point
is nonzero. Choose a monomial with a_0=b_0=1, a_1=b_1=d-1,
and all remaining pairs summing to d. Its total sum is
(p+1)d, so it lies in the middle Hodge summand. The
allowed deformation x_0^(d-2)y_0^2 survives by (1).
Therefore the period map is nonconstant: the family
really varies as a polarized Hodge structure, even
though the algebraic source sectors are globally stable.
For d=3 this argument does not apply, in agreement with
the isotrivial binary-cubic blocks.

This is another proof of genuine variation for the
relative component frame. It does not assert that every
fiber in the family has the same rational Hodge rank;
additional Hodge classes at special parameters require
separate geometric sources.

## 5. Faithful padding for an arbitrary fixed hypersurface A

The same test proves the arbitrary-hypersurface statement
of the base note without Sebastiani-Thom. Let A={F_A=0}
be any smooth degree-d hypersurface of dimension 2a, and
add k independent binary blocks. At the parameter where
all ADDED blocks are Fermat, the whole Jacobian ring is
R_A tensor the added binary Fermat rings. The projective
residue character projections for the individual added
coordinates are actual automorphism projectors even when
F_A is completely arbitrary. Each such character fixes
one monomial in each added block; its coefficient is a
vector in R_A, in the uniquely required degree. For a
fixed added block monomial deformation, distinct surviving
binary monomials still have distinct images, with their
unchanged R_A coefficients. The Galois argument at the
level of rational cohomology forces the same condition
(4) in each added block, without requiring a monomial
basis in R_A.

For d not in {3,4,6} (d=2 trivial), all added-block
characters must therefore be zero. The geometric join
map of H^(2a)_prim(A) with the k primitive root spaces is
an injection into this sector, by the exact Gram law.
The dimensions are equal: each added binary Jacobian
block must have degree d-2 (its trivial-character degree,
including the volume-form weight), and hence dimension
d-1. In H^(2(a+k)-l,l) of the enlarged hypersurface,
subtract k(d-2) from its Jacobian degree and get

   (l+1)d-2(a+k+1)-k(d-2)
       = (l-k+1)d-2(a+1),

which is precisely the degree in A corresponding to
H^(2a-(l-k),l-k). Thus the zero sector in all Hodge types
has exactly the tensor's dimensions. In particular the
join identifies the rational Hodge space of this sector
with Hdg_prim^a(A) tensor the k rational root spaces.

After transport from a very-general parameter to the
added-Fermat point, all Hodge vectors lie in this zero
sector, and each tensor Hodge class on A has a global
Hodge flat join section when roots are ordered. Conversely
actual joins and the algebraic adjoint in the base note
establish algebraicity equivalence between A and the
very-general padding. This is an exact original-A return
for arbitrary fixed A, not a proof of algebraicity of
all A. In particular, padding by the present source-rich
family cannot disguise the genuinely missing primitive
source on A.

## 6. Exact numerical checks and scope

The companion script enumerates all Fermat character tuples
in small dimensions and independently tests the complete
Galois orbit Hodge condition and the common kernel under
all binary-block monomial deformations (with the actual
Jacobian exponent inequalities). An independent pairwise
character count verifies (5) for higher dimensions. These
are finite computational receipts; the arbitrary-d,p
proof is the algebraic residue argument above.

Scope: This removes a classical global topology dependency
from the newly established split-binary source theorem and
gives an exact first-order test for Hodge jumping sectors.
The original universal GST hypothesis on arbitrary smooth
projective varieties remains the same mathematical target.

## 7. Upgrade: exact first-order test at EVERY smooth split-binary fiber

The Fermat point is not required. Let P_j be arbitrary smooth
binary forms. Their Jacobian rings R_j are standard graded
Artinian complete intersections of two degree-(d-1) equations.
They are Gorenstein with socle degree T=2d-4; multiplication
R_(j,s) x R_(j,T-s) -> R_(j,T) is perfect. The whole ring
of F=sum P_j is the tensor of these rings, multigraded by
block degrees s_j. In the middle primitive Hodge degree the
ordinary Poincare pairing is, up to a nonzero constant, the
Jacobian residue pairing (multiply numerators and take the
socle trace). This is the complementary-degree pairing part
of the classical Griffiths residue theorem. In particular
two multigraded pieces pair to zero unless EVERY pair of
block degrees adds to T.

We first establish a purely graded algebra fact. For any
nonzero w in R_(j,s) with s<=d-4, some G in R_(j,d) has
G w !=0. Indeed d<=T-s, and the perfect socle pairing gives
z in R_(j,T-s) with wz!=0. Because R_j is generated by its
degree-one elements, its degree-(T-s) piece is spanned by
products of degree d and degree T-s-d. If every degree-d
G killed w, all such products would as well, contradiction.
Conversely when s>=d-3, every degree-d element kills w
because s+d>T. This proves the exact common-annihilator
criterion, including all boundary degrees.

The monic binary-parameter tangent directions span R_(j,d):
the one omitted monomial y^d is a linear combination of
the others modulo the Jacobian ideal, by Euler's identity
for monic P_j. Thus the actual family uses every degree-d
multiplier. Multiplication in one block sends different
multigraded pieces to different multigraded pieces, so
they cannot cancel. For a tensor in a fixed multigraded
piece, apply an arbitrary linear functional to the OTHER
factors to extract a nonzero coefficient in R_(j,s).
The graded fact detects that coefficient whenever s<=d-4.
Hence the complex common first-derivative kernel consists
exactly of the pieces having every s_j>=d-3.

Now intersect with the rational Hodge space, not with an
arbitrary complex subspace. The actual block scaling
character is c_j=s_j+2 mod d. The first-derivative kernel
is invariant under all block scalings, since the degree-d
deformations are invariant. Let v be a rational vector in
this kernel and v_c a nonzero character projection. Then
its conjugate over C is v_(-c), also in the kernel because
v is rational. Suppose c_j is interior, 2<=c_j<=d-2.
The only possible degrees in this block are

    s_j=c_j-2       or       s_j=c_j+d-2.

The first is <=d-4 and therefore absent in the common
kernel. The second is >=d. Its complementary degree
T-s_j is <=d-4, again absent. Equivalently the nonzero
pieces of the opposite character in the kernel also have
degree >=d, so the two degrees cannot add to T. The
Jacobian residue pairing therefore gives

    Q_X(v_c, conjugate(v_c))=0.

But v_c is a nonzero complex primitive (p,p) class, and
Hodge-Riemann gives (-1)^p Q_X(v_c,conjugate(v_c))>0.
This contradiction excludes every interior c_j. Galois
conjugation applied to the rational block projectors
excludes c_j=+/-1 as well when phi(d)>2, exactly as
before. At d=3,4,6 the remaining characters yield the
same balanced-pattern condition as in Section 2, and
all these pieces have s_j>=d-3, hence are in the kernel.

**Exact arbitrary-parameter theorem.** At EVERY smooth
split-binary fiber, the common kernel of ALL independent
binary-block infinitesimal Hodge deformations on the
rational primitive Hodge space is precisely the explicit
stable algebraic source sector proved in the base note.
Its rank is given by (5) or the all-zero-block formula.
This theorem uses only the classical Griffiths derivative
and pairing formulas, Artinian Gorenstein duality,
Hodge-Riemann, and the actual geometric join law.

Consequently every rational Hodge class on ANY split-binary
fiber outside that actual algebraic source sector fails
one of these first-order tests. This is sharper than the
very-general rank theorem: additional special-fiber classes
must have a genuine nontrivial Hodge-locus tangent equation
at their own parameter. It also explains why transporting a
nonzero Fermat signed imbalance through an arbitrarily
chosen new binary grouping cannot supply it from the generic
plane frame. For d not in {3,4,6}, the common kernel for
any grouping requires the tuple to consist of inverse pairs
in that grouping; any nonzero signed imbalance fails every
possible such grouping. This is a definite restriction on
this particular deformation method, not on algebraicity.

The same arbitrary-parameter test applies with one arbitrary
fixed even-dimensional hypersurface block A and any number
of variable binary blocks: use the full Jacobian tensor, and
apply the first-derivative test only to the added blocks.
The argument with the conjugate character and the residue
pairing is unchanged. For d not in {3,4,6}, the common
kernel is the exact zero-character tensor of A with the
primitive root spaces. Thus the original-A faithful return
has a local first-order certificate at every padding fiber.

## 8. Exact tangent codimension for a single Fermat orbit at prime degree

For prime d>=5, p>=2, let a nonzero rational Hodge vector
belong to one rational character orbit of the Fermat variety.
It has nonzero components at EVERY unit-conjugate tuple
in that orbit. Then the rank of its independent binary
first-derivative map is exactly

    sum_j |union_(u in U_d) [ [u a_j]_d+1, d-[u b_j]_d-1 ]_Z|.   (6)

Empty intervals contribute zero. The displayed set is the
collection of ACTUAL allowed monomial parameters giving a
nonzero derivative of at least one conjugate. The rank
claim is stronger than a count of such parameters: their
nonzero output monomials have disjoint supports. Indeed if
two triples (u,j,k) and (v,l,k') yield the same surviving
output monomial, pick any coordinate outside blocks j,l;
there is one because p>=2. Its unchanged exponent forces
u=v modulo the prime d. The total added degree d then
forces j=l, and the two exponents in that block force k=k'.
Thus there is no cancellation or dependency between the
nonzero parameter derivatives. Their number proves (6).
This is the tangent codimension of the marked Hodge
condition at the point; no assertion about higher-order
smoothness of its actual Hodge locus is made.

For example d=7,p=2, tuple (1,1,6,6,2,5) is rational Hodge
since its entries pair with their opposites after regrouping.
In the displayed three binary blocks the first two give
all four monomial directions k=2,3,4,5, and the last gives
none. The marked first-order condition has codimension 8.
The same class is algebraic (opposite-paired) but does NOT
extend as a Hodge class along the whole chosen family.
This illustrates the difference between a genuine source
and a source stable in the chosen varying-fiber route.

## 9. Self-review and verification receipt

Claim: the common rational primitive Hodge kernel is exactly
the specified stable source sector for every smooth split-binary
fiber; every very-general such fiber has no other rational
Hodge classes. The actual-cycle part uses the join theorem,
root cycles and Lefschetz (1,1) only on surface factors.

Checks of the proof dependencies:
- The complete-intersection Jacobian ring follows from the fact
  that the two homogeneous partial derivatives of a binary form
  with simple projective roots have no nonzero common zero.
  Its socle degree and perfect pairing are the usual complete
  intersection Gorenstein duality (including d=2, treated separately).
- Griffiths's residue, derivative, and complementary pairing
  formulas are classical Hodge-theoretic inputs. The formulas
  needed are stated explicitly in Sections 1 and 7. No algebraic
  cycle theorem follows from a formal identification of Jacobian
  numerator vectors alone. Their actual algebraic source comes
  from the independent geometric join construction.
- The residue block degrees are genuine multigradings of the
  separated equation; degree-d multiplication is invariant under
  block action and cannot cancel different multidegree pieces.
- The rational common-kernel exclusion uses the conjugate
  character of a rational Hodge vector, not an assumption that
  arbitrary complex multigrades are separately rational. The
  sign-corrected primitive Hodge norm is strictly positive on a
  nonzero complex (p,p) vector; this is the essential step in §7.
- A globally extending rational flat Hodge section has zero
  second fundamental form at each fiber. The very-general upper
  rank bound is an analytic Hodge-locus argument, not a claim that
  arbitrary special classes can deform to such a fiber. For the
  usual Zariski very-general terminology use the classical
  algebraicity of Hodge loci; without it the proof gives the
  complement of countably many proper analytic loci.
- Nonmiddle Hodge classes on these smooth hypersurfaces are ambient.
  The strict GST converse is used in its original canonical-data
  scope, not as an assumed Hodge source theorem.

Computational receipt: `python3 gst-split-binary-infinitesimal-check.py`
passed exhaustive tuple checks for the stated thirteen (d,n) cases,
all pairwise Galois and actual exponent tests for d=2..60, n=2..14,
and exact rational Groebner-quotient multiplication/pairing checks
for TWO non-Fermat binary rings at each of degrees 3..10. The earlier
Python and Wolfram character counts agreed. Mathematical self-review
only, not independent referee or kernel verification. No Lean source
files were changed; no new Lean build is claimed. The classical
input formulas have not been independently looked up in external
sources during this pass, consistent with the owner's research
access preference.
