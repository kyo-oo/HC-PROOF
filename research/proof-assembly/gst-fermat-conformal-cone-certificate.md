# Exact conformal-cone certificate for unbounded Fermat dimensions

This extends the balanced product return to degrees 12, 14, 15, 16,
18, 20, 21, 22, and 27. Degree 25 yields a precise obstruction to this
particular return. The proof is a finite certificate on a fixed integer
lattice for each degree, not an enumeration of Hodge tuples up to a
dimension bound. The certificate implementation uses exact SymPy
integer/rational arithmetic; it is not a Lean proof.

## General finite reduction

Let a range from 1 through floor((d-1)/2), and choose one unit u in
each pair u,-u modulo d. Put B[u,a] = 2[ua]_d-d. For a tuple b of
nonzero residues, define v_a = count(a)-count(d-a). Its centered
Galois sum is Bv, since a central residue d/2 contributes zero.
A rational middle Hodge character therefore has Bv=0.

For each listed degree the accompanying script computes an integer
basis matrix K of ker(B) over Z. To verify this lattice claim it
checks B K=0, rank(K)=nullity(B), and that the gcd of all maximal
minors of K is one. By Smith normal form, the last condition is
equivalent to saturation of the column lattice. These tests prove
that every integer v in ker(B) is Kx for an integer parameter x.

Fix one of the finitely many sign vectors s in {−1,+1}^rows(K).
The closed polyhedral cone C_s={x : s_i(Kx)_i≥0} is pointed,
because K is injective. Every x belongs to at least one full-
dimensional such cone: perturb x off all nontrivial row hyperplanes
and take a sign chamber whose closure contains x. Zero rows can
have arbitrary signs. The extreme rays of a full-dimensional
pointed cone each have r−1 linearly independent active constraints,
where r=cols(K). Thus every extreme ray occurs among the primitive
integer kernel generators of the (r−1)-row submatrices of K,
with the appropriate sign. The script explicitly takes both signs.

The resulting finite ray set is filtered for each s by checking
the signs of K times each ray. Every x in C_s is a nonnegative
linear combination of linearly independent rays (conic Caratheodory).
Extend these rays, if needed, to r linearly independent rays in
C_s, assigning coefficient zero to the extra rays. All such
r-tuples are examined by the script.

For such an integer r×r basis A with nonzero determinant, write
x=A t with t≥0 and x integral. Then
x=A floor(t)+z, where z=A(t−floor(t)) is an integer point in
the half-open fundamental parallelepiped. The coordinate bounds
used by the script contain every such point; inverse multiplication
tests membership with exact rational arithmetic. The number of
integer points is |det A|, which is also checked. Thus every
integer x in the cone is a nonnegative integer combination of
primitive rays plus one of the enumerated remainders. Their
images under K are sign-compatible, so no coordinate cancellation
occurs. This proves the required finite coverage without bounding x.

For v≠0, at least one nonzero summand in this decomposition has
a signed count pattern contained in that of v. The script tests
each nonzero ray image and nonzero remainder image for a triple
T with d<sum([u t]_d:t in T)<2d for EVERY unit u. Hence if every
generator passes, every pair-free Hodge tuple with v≠0 has a
balanced triple. A tuple containing an opposite pair has one
immediately; if v=0 and no pair occurs, its length is at most one.
In particular this covers all even tuple lengths ≥6.

## Exact certificate results

Counts of independent bases include repetitions over sign cones.
The generator count is the number of distinct nonzero signed
imbalance vectors in the certificate, not the minimal Hilbert basis.

| d | kernel rank | rays | bases | max determinant | generators | failing |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 3 | 16 | 44 | 2 | 24 | 0 |
| 14 | 3 | 14 | 24 | 1 | 14 | 0 |
| 15 | 3 | 18 | 32 | 1 | 18 | 0 |
| 16 | 3 | 12 | 24 | 1 | 12 | 0 |
| 18 | 5 | 52 | 4848 | 16 | 258 | 0 |
| 20 | 5 | 66 | 22000 | 8 | 214 | 0 |
| 21 | 4 | 30 | 300 | 1 | 30 | 0 |
| 22 | 5 | 50 | 2572 | 1 | 50 | 0 |
| 25 | 2 | 4 | 4 | 1 | 4 | 4 |
| 27 | 4 | 22 | 204 | 2 | 24 | 0 |

Reproduce: python gst-fermat-conformal-cones.py 12 14 15 16 18 20 21 22 25 27

For every passing degree, induction on even dimension using the
actual resolved Shioda–Katsura map of
gst-fermat-balanced-product-return.md and the Lefschetz (1,1)
base case produces a rational algebraic source for every rational
Hodge orbit. The multiplicity-free diagonal group supplies the
single native GST word by the prime-degree graph construction.
This is an all-dimensional mathematical result for these explicit
Fermat families, not a universal proof on all projective varieties.

## Degree 25 firewall

The six-residue tuple (24,4,5,19,9,14) has centered sum zero for
every unit. It is a rational Hodge character on the Fermat
fourfold. Every three-element subset violates at least one
strict balanced inequality. In length six a triple is the only
admissible odd split into two positive even-dimensional factors.
Thus the surface-splitting criterion is genuinely insufficient.
This says nothing negative about the algebraicity of the character.
Merely increasing a degree by pulling up to d'=kd leaves this
particular failure intact for the scaled tuple: the reduction
(Z/d')^*→(Z/d)^* is surjective, and each residue sum is scaled by k.

The next distinct geometric source for this degree must therefore
be different from a first balanced split (or use a genuinely
different auxiliary cover/character, rather than just scaling).
