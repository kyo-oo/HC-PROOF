# GST marked strict return: noncommuting navigation, no collision loss

This continuation uses the native cardinal level decomposition, signed
D-fold waves, CM pairing source, and nonabelian reserve of the owner
execution. It constructs one genuine reduced left-finite carrier per
cover operator, not a merely formal multiset of correspondences.
Its arbitrary-chart transfer is unconditional **as a transfer**; the
full strict orbit below uses the already established CM cover source.

## 1. Marked cardinal multiplicity law

Let q:D→Y be a finite étale G-torsor, d=|G|, and F:D→D an
algebraic morphism, with r=qF. Suppose Y has an algebraic readout
π:Y→E to an elliptic curve such that πr is constant over each
q-fiber, and actual automorphisms t_j of Y (j=1,...,d) homotopic
to the identity, satisfying π(t_j y)=π(y)+δ_j with distinct δ_j.

Let L_j be the reduced closed image of the loci
    q(a)=q(b), r(a)=r(b)
with at least j distinct sheets of q mapping to the same right point.
More explicitly take the union, over J⊂G of cardinal j containing 1,
of the images under (q,r) of the closed equalizer
    {a : r(ha)=r(a) for all h∈J}.
The finite map (q,r) into Y×Y is proper (D projective) and quasi-finite
(because q is finite). Each image is closed and left finite.
At every geometric point (x,y), membership in L_j means precisely
w(x,y)≥j, where w counts the q-sheets over x sent to y.

Define the single reduced carrier
    K_F = ⋃_{j=1}^d (id×t_j)(L_j).
Over a fixed left point, the readout π of every unmarked right point
is the common value πr(a). After marking, it is that value plus δ_j.
Thus distinct levels are disjoint even on exceptional collision fibers.

For each integral subvariety W⊂Y, at its generic point the finite
étale pullback q^*[W] counts each separable sheet once. Over a right
point of the left fiber, its coefficient is the number of geometric
preimages times the residue degree of the right point over the
left generic point. (A generically finite separable extension has
degree equal to its geometric sheet count.) The left-finite native
point rule on K_F counts each right point once per active j, hence
exactly w times. If a right projection drops dimension, both
proper pushes vanish in that dimension. Homotopically trivial t_j
preserve Betti classes, so at every codimension
    cl(N_{K_F} Z) = r_* q^* cl(Z).
Here the first q^* on cycles denotes flat pullback and N is the
native reduced-point carrier push. The equality is on classes,
not a claim of equality of translated cycles in the Chow group.

With normalized push B=(1/d)q_* and inc=q^*, B inc=id and
    inc ((1/d) T_{K_F}) = P_G F_* inc,
    P_G=(1/d)∑_{g∈G}g_*.
There is no condition that F commute with G. This solves the
strict realization of each compressed letter with such a readout.
Any finite étale cover of arbitrary X admits this readout after
taking the product with E and using F×φ, where φ:E→E is an
isogeny. This statement supplies strict transfer, not new source
classes on arbitrary X.

## 2. Intrinsic readout in the owner affine reserve

Let A=E^n with E a fixed CM elliptic curve, K its CM field, and
Y=A/G a free affine quotient with nonzero invariant K-line in its
linear representation. All coset reserves of the prior theorem
have such a line (constant vector in a coset block).

Choose an invariant nonzero vector v and invariant linear form ℓ
with ℓ(v)≠0, using the finite group average. Scale rational
CM coordinates so v:E→A and ℓ:A→E are actual maps and
ℓv=[m] for a positive integer m. Let M=|G|, and recenter the
affine wave as in the prior affine_marks_torsion_after_recenter
law, so M kills all translation marks. Then Mℓ is invariant for
the full affine action and descends as π:Y→E. Translation by
v(t) descends as t_Y, since the linear deck action fixes v.
It is homotopic to the identity via a path in E. Its readout
shift is Mm t, which is surjective on E(C). Choose d distinct
shifts. Every actual integral CM map F preserving the invariant
line and kerℓ has ℓF=λℓ for some λ, and for the integral scalar
choices used below πqF=λπq. Thus the marked carrier lives on the
original Y; no added chart dimension is needed.

## 3. Signed CM D-fold: independent navigation without independent
   actual CM embeddings

On H^{p,p}(A,C)=∧^p V_+ ⊗ ∧^p V_-, split each half into the
one distinguished line and its complement. Four occupancy
sectors are indexed by the two bits recording line inclusion.
Every deck action preserves them, so P_G preserves them.

Choose a rational CM basis respecting this split. Diagonal
integral CM isogenies have distinct monomial eigenvalues at
each weight for a generic diagonal choice. Indeed the two
embeddings of K⊗_Q C are independent coordinates; distinct
monomials give a nonzero difference polynomial. Integral CM
lattice coordinates are polynomially dense (a nonzero
polynomial cannot vanish on every integral tuple). Clearing
the fixed basis denominators still leaves a dense lattice.
Lagrange polynomials in a generic diagonal operator give all
monomial readout projections in the complex operator span.
The span of actual isogeny pullbacks preserving the split
is an algebra since composition is actual. It is also in the
span of pushforwards: for an isogeny F, choose an integral
inverse-isogeny F'=m F^{-1}; on degree k,
F'_*=(deg F') m^{-k} F^*.

For a shear within the complement, rank-one replacement gives
on each exterior half the identity plus one linear term; two
replacements by the same coordinate vanish. Consequently
    T(a,b)=I+aP+bQ+abR,
where a,b are the CM embedding values of the same scalar,
P,Q are the independent plus/minus replacements. Choose a
nonreal CM generator η with embeddings a≠b and use signed
actual shear parameters ±L, ±Lη after clearing denominators
(the common L is absorbed into P,Q,R).
With D_{a,b}=T(a,b)-T(-a,-b), we have
    P=(D_{a,b}-bD_{1,1})/(2(a-b)),
    Q=(aD_{1,1}-D_{a,b})/(2(a-b)).
These equations cancel the mixed term exactly. The owner
signed wave therefore generates independent directions in the
complexified span without choosing unrelated actual embeddings.
Replacing indices one at a time connects any two subsets in
the same occupancy sector. Multiplying on both sides by monomial
readout projections gives every matrix unit of that sector.
Consequently the cover operator span contains the entire
block-diagonal End algebra.

## 4. Compression breaks strict eigenvalue collisions

The split maps inc=q^*, B=(1/d)q_* preserve the four occupancy
sectors after identifying Y with the deck-invariant space.
For each operator S of an invariant block, inc S B is an operator
of the corresponding ambient block and B(inc S B)inc=S.
Thus the compression of the full block operator span gives the
full invariant block operator span. Each compressed generating
operator is represented, up to the rational factor 1/d, by the
individual genuine carrier K_F above.

The existing owner CM pairing source theorem and finite quotient
source descent give a finite rational native source frame on Y.
Choose a rational seed with a nonzero projection on each nonzero
occupancy block (a finite union of proper linear subspaces cannot
cover the rational source frame span). For each such block choose
a complex basis in which that seed has all coordinates nonzero,
and an operator diagonal in that basis with distinct eigenvalues
across every block. Its Krylov determinant is nonzero by the
Vandermonde formula. Since this operator belongs to the complex
span of a finite set of rational realized letters, that determinant
is a nonzero polynomial in their coefficients. Polynomial density
of rational tuples produces an actual rational strict word and
the fixed rational seed with complete orbit at that weight.

Hence the intrinsic-readout affine CM quotient family has a
single rational strict word at each weight, even for noncommuting
holonomy and repeated commuting-graph eigenvalues. This is a
word of individually realized carriers, not a claim that one
commuting endomorphism graph suffices.

## 5. Verification boundary

GSTOwnerTaggedStrictReturn kernel-checks the cardinal weights,
tag disjointness, signed wave separation and split compression.
The geometric construction and CM monomial generation above are
mathematical derivations using the existing owner comparison
laws, not fully instantiated scheme-level Lean theorems.
check.py independently verifies the signed formula and finite
torsor fibers including actual collisions, and signed exterior
invariant ranks on the doubled S3 model. These experiments do
not prove source existence independently. The unrestricted
source existence target on an arbitrary original chart is not
asserted by this result.
