# H08/H09 direct distribution-cycle source and integral three-prime closure

Base 30cd97d15a6dffdf63e35e86f52271230bfea276. This is an actual
source construction in the existing atlas, not another replacement
of the universal GST hypothesis. The exact coefficient calculation
below supplies all odd-prime standard distribution sources via a
complete intersection, and a new integral filtration argument
removes every three-prime torsion correction using two-prime sources.
The generic arbitrary-X source statement is not inferred from this
Fermat family. All cycle classes have rational coefficients unless
scalar extension to the character field is explicitly indicated.

## 1. Exact actual cycle for the standard distribution character

Let p=2k+1 be an odd prime, c>=2, d=pc. On the smooth Fermat
hypersurface F={sum_(i=0)^p x_i^d=0} in P^p, set

    y_i=x_i^c (0<=i<p), q=prod_(i<p) x_i, z=x_p^p,
    e_j=e_j(y_0,...,y_(p-1)), gamma^c=-p.

Use the actual projective subscheme Z defined by

    e_1=...=e_k=0,     z-gamma q=0.                         (1)

It has pure codimension k+1 in P^p. In fact the ring in the y_i
is finite over the polynomial ring in all elementary symmetric
functions. The first k elementary functions form a regular
sequence, as their common zero set has codimension k and the
ambient polynomial ring is Cohen-Macaulay. The x_i^c substitution
is finite free, preserving that sequence. The last equation is
monic in the new variable x_p, hence a nonzero divisor modulo it.
Thus (1) is an actual projective complete intersection, with
fundamental algebraic cycle of dimension k, counting scheme
multiplicities if necessary.

Write P_p(y)=sum_i y_i^p. Newton's identity in the symmetric
polynomial ring yields

    P_p = p e_p + sum_(i=1)^k e_i G_i(e_1,...,e_p),         (2)

with G_i weighted homogeneous of weight p-i for wt(e_j)=j.
Indeed each non-e_p monomial of weight p in P_p must contain
some e_i with i<=k (two indices >k already have weight >p).
Assign each monomial to its smallest such i. Since q^c=e_p,
we get the exact decomposition of the Fermat equation

    F = sum_(i=1)^k e_i G_i + f g,
    f=z-gamma q,
    g=sum_(t=0)^(c-1) z^(c-1-t)(gamma q)^t.                 (3)

This proves Z lies on F. It is exactly the equation model of
Aoki's standard cycle cited in Dot's saved report (Theorem 2-1
and Remark 2-2, *Some new algebraic cycles on Fermat varieties*,
1987). Mere incidence in F is NOT the required source theorem;
we now compute the required primitive character coefficient
independently of the cited Aoki period result.

## 2. Primitive residue coefficient, all p and c

Use the classical complete-intersection residue formula: on a
smooth hypersurface of even dimension 2k and degree d, when
F=sum_(i=1)^(k+1) f_i g_i and (f_i) is a projective complete
intersection of dimension k, its primitive cycle class is the
Griffiths residue of the Jacobian determinant of the ordered
list (f_1,g_1,...,f_(k+1),g_(k+1)), divided by F^(k+1), times
a nonzero normalization scalar. The representative polynomial
is taken in the degree-(k+1)d-(2k+2) Jacobian ring. The precise
sign/factorial convention is immaterial for nonvanishing.
This is the usual complete-intersection algebraic-cycle residue
identity (also stated as the complete-intersection class formula
in Villaflor Loyola's *Periods of complete intersection algebraic
cycles*). Here it is used with the ordinary top-dimensional
fundamental cycle, not with an arbitrary residue polynomial
asserted to be algebraic. If the formula is stated for smooth
complete intersections, extend to our regular-sequence scheme:
vary the homogeneous f_i,g_i of the same degrees in their affine
parameter spaces, near the given point, where F remains smooth
and (f_i) remains a regular sequence. The universal complete
intersection there is flat. Smooth complete intersections form
a dense open and their cycle classes specialize to the given
fundamental cycle; the residue expression varies in the smooth
hypersurface family as well. The class identity survives at the
given point. All degrees of the f_i and g_i here are positive.

We compute the coefficient of the monomial

    M = prod_(i=0)^(p-1) x_i^(ic) * x_p^(pc-p-1).             (4)

Row permutations of the Jacobian only affect sign, so order its
rows by e_1,...,e_k,G_1,...,G_k,f,g. The first p-1 rows depend only
on x_0,...,x_(p-1). In the last two differential rows,

    df wedge dg = (-gamma*g_z - g_q) dq wedge dz.

The term in parentheses with z-power c-2 and q-power 0 is
exactly -gamma*c*z^(c-2): the t=0 term of g_z contributes
-gamma(c-1), and the t=1 term of g_q contributes -gamma.
Every other term has lower z-power. Since dz=p*x_p^(p-1) dx_p,
only this single term can contribute to the x_p-power pc-p-1
in (4). It supplies coefficient -gamma*c*p. The remaining minor
is the p-variable Jacobian of e_1,...,e_k,G_1,...,G_k,q.

The chain rule in the first p-1 rows, and the last row dq, give
exactly

    det_x d(e_1,...,e_k,G_1,...,G_k,q)
      = c^(p-1) det_y d(e_1,...,e_k,G_1,...,G_k,e_p).         (5)

Indeed the term in the expansion along the last row at index j
has factor (q/x_j) prod_(i!=j) x_i^(c-1)=prod_(i!=j) y_i.
This is precisely the partial derivative of e_p in y_j.
The equality is polynomial and so also holds at coordinates zero.

The symmetric Jacobian on the right of (5) factors into the
Jacobian in the elementary variables e and the elementary
symmetric Vandermonde Jacobian. The first determinant is a
CONSTANT: the sum of the weights of its output rows is
sum_(j=1)^p j, equal to the sum of its input weights. Each
nonzero determinant term has weight zero, so no positive-weight
variable occurs. Evaluate at e=0. From the generating identity

    sum_(n>=1) P_n t^n/n = -log(1-e_1 t+e_2 t^2-...-e_p t^p)

(the final sign is minus because p odd), the coefficient of
e_i e_(p-i) in P_p is -p, for every 1<=i<=k. Hence the linear
part of G_i is -p e_(p-i); no other elementary variable can have
the same weight. Together with the rows e_1,...,e_k,e_p this
gives determinant of absolute value p^k. Therefore (5) equals

    +/- c^(p-1) p^k prod_(i<j)(y_j-y_i).

For completeness the entire last-row wedge is

    df wedge dg = -c gamma sum_(t=0)^(c-2)
       (gamma q)^t z^(c-2-t) dq wedge dz.

Thus the whole determinant, up to overall sign, is

    c^p p^(k+1) prod_(i<j)(x_j^c-x_i^c)
      sum_(t=0)^(c-2) gamma^(t+1) q^t x_p^(p(c-1-t)-1).

Each displayed monomial already has all exponents <=d-2.
Their characters are the full distribution preimages with
a=t+1, up to permutation of the first p entries. This single
actual cycle therefore simultaneously supplies each such
nonzero distribution orbit, not just the chosen a=1.

The coefficient of prod_i y_i^i in the Vandermonde is 1 (up to
consistent order sign), by its determinantal expansion. Combining
with the final two rows gives the exact nonzero coefficient

    coeff_M det Jac = +/- gamma c^p p^(k+1) != 0.            (6)

All exponents in (4) are between 0 and d-2 because c>=2;
its total degree is (k+1)d-(p+1). On the Fermat hypersurface the
Jacobian ideal is generated by x_i^(d-1), so the nonzero coefficient
survives in the Jacobian ring with no reduction cancellation.
Under the coordinate root-of-unity pullbacks, (4) times the
residue volume form has character

    b=(1,1+c,...,1+(p-1)c,d-p),

exactly the standard distribution tuple of the branch. Thus the
actual primitive class of Z has nonzero projection to that line.
The rational graph projectors separate the Galois orbit, or
work over the cyclotomic character field and use rational span
descent. Either way the entire rational distribution orbit has
an actual rational algebraic source. There is no tensor square-
root step. This direct derivation includes all odd primes and c>=2;
for p=2 the distribution tuple is directly a surface Hodge class
and Lefschetz (1,1) gives its cycle, as in the branch. The c=1
relation is trivial in the odd distribution group.

## 3. All distributions at arbitrary conductors now have direct sources

The existing `gst-fermat-universal-distribution-lattice.md` section 3
proves that every nontrivial distribution relation at arbitrary d
is a Galois translate up to sign of a standard tuple at conductor
pc|d, scaled by d/(pc). Coordinate-power maps of smooth Fermat
hypersurfaces are finite, and their actual pullback carries the
primitive eigenline nontrivially to the scaled one. Thus (6)
supplies every generator of R_d in every degree; it does not assume
independent algebraicity of any other character.

Use the existing exact geometric concatenation, opposite-pair
cancellation and product-return maps of `gst-fermat-distribution-source.md`.
Hence every Hodge tuple whose integral imbalance belongs to R_d
has a constructive algebraic source. This by itself closes every
prime-power degree and twice an odd prime-power degree, in all
dimensions, because their odd distribution quotient has no torsion.
It also closes the distribution portion of every mixed degree in
arbitrary dimension. Dot's prior conclusion used Aoki's period
theorem for this step; (6) instead computes it via the classical
complete-intersection residue identity. No claim of historical
novelty for the known Aoki cycles is made.

## 4. Three-prime torsion is generated integrally by two-prime sources

We now remove the mixed torsion for a new infinite family, using
the branch's exact unsigned integral normal form, not a rational
rank extrapolation. Denote the ordinary distribution lattice by
D_d, its negation involution by j, and put

    E_d/R_d = D_d / ((1+j)D_d + <[0],[1/2]>)

where the self-opposite [1/2] exists only for even d. The old proof
shows D_d free, and every torsion element in E_d/R_d comes from
an element of D_d fixed by j. The latter holds because before
killing the self-opposite symbols the torsion is the fixed lattice
modulo norms, and those symbols themselves are fixed torsion.
In this section we work with fixed representatives before quotient.

Write d=prod m_i, m_i prime powers, and filter D_d by support size
of its full-order coordinates. Let F_t be the free subgroup of
normal forms of support size at most t. The normal form is
compatible with negation, and its associated graded is

    F_t/F_(t-1) = direct sum_(|S|=t) tensor_(i in S) W_i,
    W_i=Z[U_(m_i)]/Z N_i,
    N_i=sum_(u in U_(m_i)) [u].

The action in each factor is u -> -u. For m_i=2, W_i=0 and
that factor contributes no positive-support summand. For m_i>2,
choose inverse-pair representatives a_1,...,a_b. Before quotient,
the unit permutation lattice is b copies of Z[C2]. Replace the
first regular generator a_1 by sum_l a_l, leaving all others;
this is an equivariant unimodular change of regular generators.
Then N_i=(1+j)sum_l a_l, so

    W_i = Z_sign direct-sum Z[C2]^(b-1).                    (7)

Tensoring a regular module with any free integral module under
diagonal action produces a regular module: g tensor v maps to
g tensor g^(-1)v, with the second factor trivial in the target.
Therefore tensor_(i in S) W_i has one sign^|S| factor, plus
regular modules. In particular its fixed lattice modulo norms
(the degree-zero Tate cohomology) is F2 if |S| is even, and zero
if |S| is odd. This is a genuine integral assertion, not just a
rational decomposition of the involution.

If at most three factors m_i are >2, take any j-fixed x in D_d.
On the top support of size three its image is a norm because that
associated-graded summand has odd support. Lift a norm preimage
through the surjection from F_3, subtract its norm in D_d, and
get a fixed element in F_2. (If no support three, skip this step.)
The only possible nontrivial norm classes in support two are the
one-bit factors indexed by pairs (i,j) with m_i,m_j>2.

For each such pair use the known nonzero order-two odd quotient
atom at degree m_i*m_j. It has a j-fixed lift u_ij in that pair's
ordinary lattice. Its top-support image must be nonzero modulo
norms in W_i tensor W_j: otherwise subtract a lifted norm to move
the fixed representative into support <=1. Support one also has
zero fixed-mod-norm, so another subtraction moves it to support
zero, generated by [0], which is killed in the odd quotient.
This would contradict the nonzero pair atom. Thus u_ij supplies
exactly the one required bit in the pair's grade-two channel.
The natural inclusion of fractions of degree m_i*m_j into those
of degree d induces a map of ordinary lattices (distribution
relations at the smaller primes have the same full lift fiber
inside that subgroup). On pure normal forms supported in that
pair the equations and involution agree, so the top image is
exactly in its specified grade-two summand. No norm class of an
unrelated pair is required in the argument.

Subtract a suitable sum of these fixed pair representatives
from x to kill its grade-two fixed-mod-norm class. Lift the
remaining norm and subtract it, reaching F_1. Its grade-one part
is again a norm, and the final residue lies in F_0=Z[0], killed
in E_d/R_d. All operations used integer lifts and norms. This
is a constructive integral filtration proof that

    K_d = R_d + sum_(pairs m_i,m_j>2) image(K_(m_i*m_j)).    (8)

Here K_d=ker F_d denotes the Hodge imbalance kernel of the branch
(not the Fermat hypersurface). No statement about four or more
nontrivial prime-power supports is inferred; support four can
have another nontrivial Tate bit.

By the already established two-prime torsion transfer theorem,
each pair atom itself is imported from its minimal conductor
(odd primes themselves, and 4 for a nontrivial two-primary
factor). All finite coordinate-power maps are actual geometric
pull/push with the stated character matching. Thus if every pair
has one algebraic minimal atom, the direct distribution sources
from sections 1-3 combined with (8) give an actual algebraic
source for EVERY Hodge character of every-dimensional Fermat
hypersurface of degree d. This removes the entire mixed torsion,
not just its rational span.

## 5. New closed source families within this route

The branch already has actual surface atoms at minimal conductors
12,20,28,15,21, and auxiliary surface transfers from 66 and 78
for the pair conductors 33,39. Hence (8) gives all-dimensional
source closure for arbitrary exponents of the prime triples

    {2,3,5}, {2,3,7}.

For the exponent of 2 equal to one, the m_i=2 channel vanishes
and the same proof applies; omitted prime factors are covered
by the one- and two-prime results. At all these degrees the
nonmiddle Hodge classes are ambient by weak and hard Lefschetz;
odd-dimensional Fermat varieties have only those even-degree
ambient classes. Thus genuine all-weight rational Hodge
algebraicity for these Fermat families follows. The actual GST fold is especially direct here. The diagonal
root-of-unity automorphisms act on the middle Hodge fiber by
pairwise distinct one-dimensional split characters, including
the one trivial hyperplane channel. Take a finite actual cycle
list Z_j which supplies each such line by the above recipe.
A rational polynomial combination sum t^j Z_j with integer t
outside the finitely many roots of all seed-coordinate
polynomials has no zero coordinate. Enumerate the actual
forward graph letters T_g of the diagonal automorphisms.
The one rational word sum s^j T_(g_j) has distinct eigenvalues
for integer s outside the finitely many roots of their pairwise
eigenvalue-difference polynomials. The orbit determinant is the
product of the nonzero seed coordinates and a Vandermonde.
This is exactly the original realized native single-fold law,
extending section 4 of `gst-fermat-prime-degree-graph-closure.md`
to the new degrees, with no abstract nonrealized matrix unit.
Other weights are one-dimensional or zero and use the existing
zero-word construction. The conclusion is classical mathematical,
not a new Lean kernel receipt.

The actual cycle recipe is: express the integer imbalance via
(8); represent each distribution atom by (1), each pair atom by
the verified surface tuple/transfer, and apply the actual finite
coordinate powers, Galois projectors, concatenation and inverse
pair cancellation to get the target rational Hodge orbit. This
produces geometric sources, rather than simply computing the
rank of a candidate orbit.

## 6. Actual varying hypersurface families supplied by this proof

For any covered degree d not in {3,4,6}, keep the Fermat core
A of even dimension 2a fixed and vary independently k smooth
binary forms P_j of degree d. Form the smooth hypersurfaces

    Y = { F_A(x) + sum_j P_j(u_j,v_j) = 0 }.

Section 7 of `gst-split-binary-monodromy-join.md` computes the
whole very-general primitive Hodge space as the actual join
of Hdg_prim^a(A) with the k primitive root-difference spaces
(Tate shifted by k). Its dimension is

    dim Hdg_prim^a(A) * (d-1)^k.

Here every coefficient on A is now independently built by the
residue/distribution and pair-atom constructions, not assumed
algebraic. On the finite ordered-root cover the relative join
of each actual source on A with the root-difference cycles
is an actual relative Chow cycle throughout the smooth family.
The Gram identity in that note gives full rank of these joins.
Together with the ambient hyperplane power, they therefore
supply the entire rational Hodge space on very-general Y.
This gives the original all-weight GST law by the strict
compiler on genuinely varying fibers, in addition to the
constant Fermat family. The result holds for arbitrary k and
covered three-prime degree exponents. Special fibers with
extra Hodge directions remain outside this particular conclusion.

## 7. Checks, audit and continuation

`gst-fermat-distribution-residue-check.py` verifies the full
Newton decomposition, elementary Jacobian determinant at 0 for
p=3,5,7,11,13,17, and direct polynomial minors for p=3,5 and
c=2,3. The last computed absolute coefficients without gamma
are respectively 72,243,4000,30375. It independently checks
full parity rank from distribution vectors and pair atoms at 17
three-prime degrees, including 30,60,84,105,210,231,330,390,630,900.
The filtration proof, not these samples, supplies universality
within its stated number-of-primes range. The exact external
classical input is the complete-intersection residue formula
spelled out in section 2; the p,c-specific period is independently
derived, not inferred from a numeric scan. This turn has not
retrieved the original formula paper independently. All other
Fermat geometric maps are in the pinned branch's explicit proofs.

A separate surface-only catalog experiment gives a new saturated
certificate at degree 288 (442 catalog vectors, rank 95/95, unit
Smith factors); degree 78 is rechecked. Other tested degrees
90,120,126,140,150,168,180,210,234,252,270,300,336,360,378,420,
450,504,540 fail full rational surface rank, showing why a
pure surface-only repeat of the old compiler is insufficient.

The self-audit checked the grading of (4), the complete
intersection regularity and possible singularity, primitivity
of the character and the actual source pairing, and the integral
versus rational nature of (8). The direct source construction
is established in this Fermat scope using the stated classical
residue identity. It does not cover the original arbitrary-X
source gate: no transfer of a general primitive Hodge class to
a Fermat character has been proven, nor is such a transfer
assumed. The next genuine source obligations for this route
are unmatched two-prime atoms and possible additional even
supports of size >=4, not a repeat of the distribution proof.
An extended exact auxiliary-conductor scan for (5,7) at
multipliers 20,24,30,36,40,42,48,60,72, for (2,11) at
15,18,20,24,30,36,40,42,48, and (2,13) at
12,15,18,20,24,30,36,40 found no source using the existing
distribution-plus-surface menu (maximum tested conductor 2520).
These finite negatives do not rule out other geometric source
constructions. Wolfram independently returned the -p mixed
Newton coefficients for each i and p=3,5,7,11,13,17, agreeing
with the absolute determinant factors.
