# Actual effective Chow-space target for the modular GST batch

This is a geometric refinement of proof.md, using only the
previously derived actual resolution, native exceptional deposits,
and the owner's modular batch compiler. Its purpose is to specify
a SINGLE effective cycle target for a future geometric
source-birth construction, not to assert a missing existence law.

Let R_m be the smooth projective ordered resolution of Y_m and
U=X-F the fixed affine chart. Fix one weight p, and let C be
an integral lattice in the genuine residual Tate target modulo a
known native rational sector W (or modulo the lower weight
subspace when it has already been discharged). Choose an integral
basis x_0,...,x_(c-1). Use the lattice obtained by intersecting
with integral cohomology modulo torsion and saturating the
already removed subspace. Thus all integral native vertex reads
do have integral coordinates in C.

For a prime ell and m=ell^r>c, the prescribed class is the
positive-jet packet

    B = sum_(i=0..c-1) (T-id)^(m-1-i) e_0(x_i).

It suffices to produce ONE effective integral codimension-(p+1)
cycle Z on R_m whose exceptional reads on U are congruent to
B modulo ell C. In fact it suffices to check the selected
c addresses m-1-j: the integer receipt matrix is upper triangular
unit modulo ell. No exact auxiliary Hodge class or exact degree
is prescribed. The checked inverse compiler gives the original
cycles. This makes the target an actual Chow parameter point
with a finite residue-table test, rather than a freely assigned
cohomological input.

## Effective rather than signed source: no extra obstruction

Suppose an integral signed cycle Z has the required receipts.
Write its negative part as sum_i b_i [V_i]. Each V_i is an
irreducible codimension-q subvariety of R_m, q=p+1>=1.
Pick N with ell N>=max_i b_i and set I to the ideal of their
reduced union. For a sufficiently high power of any very
ample bundle, I^N times that power is globally generated.
Choose q general sections. Their zero divisors meet properly:
in any partial intersection of i<q divisors every component
has codimension i and therefore cannot be contained in the
codimension-q base locus. The next section can avoid all those
finitely many components. The resulting effective complete
intersection E has codimension q and includes each V_i.

At the generic point eta_i of V_i, the local ring of R_m is
regular of dimension q. The q equations lie in its N-th power
of the maximal ideal and form a parameter ideal J by proper
intersection. The intersection coefficient of V_i is

    length(O_(R_m,eta_i)/J)
       >= length(O_(R_m,eta_i)/m_(eta_i)^N) >= N.

The last inequality follows from the nonzero successive
graded pieces in the regular local ring. Hence Z+ell E is
effective. Since the actual read operations on U and passage
to C are integral, its receipt differs from that of Z by an
ell-multiple. It has precisely the same decisive modular
triangular test. No unproved choice of an original class
preimage entered this effective-correction operation.

## Exact relation to rational native completeness

Conversely, if the full rational original source statement is
known, it supplies rational cycle representatives for a finite
target lattice basis. Clear one common positive denominator D
to obtain an integral representative of each D x_i. Choose a
prime ell not dividing D, and multiply all these cycles by an
integer t with tD=1 mod ell. They are now actual modular unit
digit witnesses. Integral exceptional deposits, the integer
cyclic differences, and closure in R_m give a signed integral
batch. Apply the effective correction above.

Thus the following equivalent target is very concrete:

    for each original X,p and chosen target coordinates,
    there exist ell, r, and ONE effective integral Z on R_(ell^r)
    whose selected c-by-c native receipt matrix det is a unit
    modulo ell.

The quantifiers over prime, depth, degree, number of components
and actual cycle are existential. The determinant criterion is
the checked GSTOwnerPrimeNativeBatch native-return condition.
The effective correction is elementary actual projective geometry,
not new Lean formalization. No bounded degree of such cycles
is claimed. The effective formulation eliminates sign and
coefficient bookkeeping in a potential Chow-space search; it
does not assert the required Chow-space point actually exists
for arbitrary X,p. On the present source-conservative conic
charts the missing geometric source-birth law still has to
supply that point independently.
